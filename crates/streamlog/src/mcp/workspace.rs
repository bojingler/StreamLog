//! The workspace of the server: its directory, the files it may read and write there, the
//! transcript, and the evaluations that outlive a call (handles).

use super::run::OpenRun;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use streamlog_pim::Answers;
use streamlog_syntax::Files;

/// The most evaluations open at one time: opening one more closes the oldest.
pub const MAX_HANDLES: usize = 16;

/// The size at which the transcript is rotated.
const TRANSCRIPT_CAP: u64 = 10 << 20;

/// A lock of the rotation older than this was left by a server that died.
const STALE_LOCK: Duration = Duration::from_secs(10);

/// A query with answers left: its search, its variables, and the answers found by a call
/// the client cancelled, which the next call returns first.
pub struct OpenQuery {
    pub answers: Answers,
    pub vars: Vec<String>,
    pub program: String,
    pub query: String,
    pub pending: Vec<(String, crate::json::Json)>,
}

/// An evaluation that outlives its call.
pub enum Open {
    Query(Box<OpenQuery>),
    Run(Box<OpenRun>),
    /// The reference machine, stepped by `ref_step`.
    Step(Box<super::step::Stepper>),
}

pub struct Workspace {
    /// The directory, symbolic links resolved.
    pub root: PathBuf,
    transcript: Option<PathBuf>,
    handles: Vec<(String, Open)>,
    next_handle: u64,
}

/// The file at `path` with symbolic links resolved, if it is inside `root`.
fn within(root: &Path, path: &Path) -> io::Result<PathBuf> {
    let canonical = std::fs::canonicalize(path)?;
    if canonical.starts_with(root) {
        Ok(canonical)
    } else {
        Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!("{} is outside the directory of the server", path.display()),
        ))
    }
}

/// The files of a program, read inside the directory of the server only: its sources, one of them perhaps as it is
/// being edited, and those of its tables.
pub struct Inside {
    root: PathBuf,
    edited: Option<(PathBuf, String)>,
    /// Every source that was read, with what was read.
    pub read: Vec<(PathBuf, String)>,
}

impl Files for Inside {
    fn source(&mut self, path: &Path) -> io::Result<String> {
        let canonical = within(&self.root, path)?;
        let text = match &self.edited {
            Some((file, text)) if *file == canonical => text.clone(),
            _ => streamlog_syntax::read_source(&canonical)?,
        };
        self.read.push((canonical, text.clone()));
        Ok(text)
    }

    fn table(&mut self, path: &Path) -> io::Result<Vec<u8>> {
        std::fs::read(within(&self.root, path)?)
    }
}

impl Workspace {
    pub fn new(root: PathBuf, transcript: Option<PathBuf>) -> Workspace {
        Workspace { root, transcript, handles: Vec::new(), next_handle: 1 }
    }

    // -- files ------------------------------------------------------------------------

    /// The file at `path` (relative to the directory, or absolute), with symbolic links
    /// resolved, if it is inside the directory.
    pub fn inside(&self, path: &Path) -> io::Result<PathBuf> {
        within(&self.root, path)
    }

    /// The name by which a tool refers to a file: its path relative to the directory, if it
    /// is inside it.
    pub fn program_path(&self, given: &str) -> Result<String, String> {
        let path = Path::new(given);
        let canonical = self.inside(path).map_err(|e| format!("{given}: {e}"))?;
        if !canonical.is_file() {
            return Err(format!("{given} is not a file"));
        }
        let relative =
            canonical.strip_prefix(&self.root).map_err(|_| format!("{given} is outside the directory"))?;
        Ok(relative.display().to_string())
    }

    /// How the loader reads the files of a program here ([`Inside`]), with the text of the file `edited`, if one is named.
    pub fn reader(&self, edited: Option<(PathBuf, String)>) -> Inside {
        Inside { root: self.root.clone(), edited, read: Vec::new() }
    }

    // -- the transcript ----------------------------------------------------------------

    /// Appends an entry: the time, the tool, the program and a summary, then the detail
    /// lines, indented. One write, to the file opened by its path for this entry alone, so
    /// that two servers never interleave their lines and a file that another server rotated
    /// is not written to any more.
    pub fn transcribe(&self, tool: &str, program: &str, summary: &str, detail: &[String]) {
        let Some(path) = &self.transcript else { return };
        let mut entry = format!("{}  {tool:<11} {program}  {summary}\n", clock());
        for line in detail.iter().take(12) {
            entry.push_str(&format!("          {line}\n"));
        }
        if detail.len() > 12 {
            entry.push_str(&format!("          … and {} more lines\n", detail.len() - 12));
        }
        let _ = Self::append(path, &entry);
    }

    fn append(path: &Path, entry: &str) -> io::Result<()> {
        if let Some(dir) = path.parent() {
            if !dir.exists() {
                std::fs::create_dir_all(dir)?;
                // The default place, `.streamlog/`, is never committed.
                if dir.file_name().is_some_and(|n| n == ".streamlog") {
                    std::fs::write(dir.join(".gitignore"), "*\n")?;
                }
            }
        }
        let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path)?;
        file.write_all(entry.as_bytes())?;
        let size = file.metadata()?.len();
        drop(file);
        if size > TRANSCRIPT_CAP {
            Self::rotate(path)?;
        }
        Ok(())
    }

    /// Renames a transcript past its cap to `<name>.1`, under a lock file created
    /// exclusively that names its owner and its time. A lock older than ten seconds was left
    /// by a server that died, and is taken over.
    fn rotate(path: &Path) -> io::Result<()> {
        let lock = path.with_extension("lock");
        let take = || {
            let mut f = std::fs::OpenOptions::new().write(true).create_new(true).open(&lock)?;
            writeln!(f, "process {} at {}", std::process::id(), clock())
        };
        if take().is_err() {
            let stale = std::fs::metadata(&lock)
                .and_then(|m| m.modified())
                .is_ok_and(|t| t.elapsed().unwrap_or_default() > STALE_LOCK);
            if !stale {
                return Ok(());
            }
            std::fs::remove_file(&lock)?;
            take()?;
        }
        // Another server may have rotated the file meanwhile.
        if std::fs::metadata(path).is_ok_and(|m| m.len() > TRANSCRIPT_CAP) {
            let mut rotated = path.as_os_str().to_owned();
            rotated.push(".1");
            std::fs::rename(path, PathBuf::from(rotated))?;
        }
        std::fs::remove_file(&lock)
    }

    // -- handles ---------------------------------------------------------------------

    /// Opens a handle for an evaluation; returns its name, and the evaluation it closed to
    /// make room, if it had to, with what became of it.
    pub fn open(&mut self, prefix: &str, open: Open) -> (String, Option<(String, String)>) {
        let mut closed = None;
        if self.handles.len() >= MAX_HANDLES {
            let (name, oldest) = self.handles.remove(0);
            closed = Some((name, close(oldest)));
        }
        let name = format!("{prefix}{}", self.next_handle);
        self.next_handle += 1;
        self.handles.push((name.clone(), open));
        (name, closed)
    }

    /// Takes the evaluation of a handle out of the workspace; [`Workspace::reopen`] puts it
    /// back under the same name.
    pub fn take(&mut self, name: &str) -> Option<Open> {
        let at = self.handles.iter().position(|(n, _)| n == name)?;
        Some(self.handles.remove(at).1)
    }

    pub fn reopen(&mut self, name: String, open: Open) {
        self.handles.push((name, open));
    }

    pub fn handle_names(&self) -> Vec<String> {
        self.handles.iter().map(|(n, _)| n.clone()).collect()
    }
}

/// Ends an evaluation: a query is dropped, a run is stopped from outside. What became of it,
/// in words.
pub fn close(open: Open) -> String {
    match open {
        Open::Query(open) => format!("the query `{}` was closed", open.query),
        Open::Step(stepper) => {
            format!("the stepping of {} was closed after {} transitions", stepper.program, stepper.steps)
        }
        Open::Run(mut run) => format!("{}: stopped from outside (status 4)", run.stop()),
    }
}

/// The time of day in UTC, `hh:mm:ss`: the standard library knows no time zone.
pub fn clock() -> String {
    let secs = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs()) % 86_400;
    format!("{:02}:{:02}:{:02}Z", secs / 3600, secs / 60 % 60, secs % 60)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_transcript_is_rotated_past_its_cap_and_a_stale_lock_does_not_block_it() {
        let dir = std::env::temp_dir().join(format!("streamlog-transcript-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("transcript.log");
        let ws = Workspace::new(dir.clone(), Some(path.clone()));
        // One entry is one line plus its detail.
        ws.transcribe("check", "a.kl1", "ok", &["detail".into()]);
        assert_eq!(std::fs::read_to_string(&path).unwrap().lines().count(), 2);
        // Past the cap, the next entry rotates the file.
        std::fs::write(&path, vec![b'x'; TRANSCRIPT_CAP as usize + 1]).unwrap();
        ws.transcribe("check", "a.kl1", "ok", &[]);
        assert!(dir.join("transcript.log.1").exists());
        assert!(!path.exists() || std::fs::metadata(&path).unwrap().len() < 1000);
        // A fresh lock held by another server: no rotation now, and nothing is lost.
        std::fs::write(&path, vec![b'y'; TRANSCRIPT_CAP as usize + 1]).unwrap();
        std::fs::write(path.with_extension("lock"), "process 1 at 00:00:00Z\n").unwrap();
        ws.transcribe("check", "a.kl1", "ok", &[]);
        assert!(std::fs::metadata(&path).unwrap().len() > TRANSCRIPT_CAP);
        // A lock left by a server that died (older than ten seconds) is taken over.
        let old = SystemTime::now() - Duration::from_secs(60);
        std::fs::File::options()
            .write(true)
            .open(path.with_extension("lock"))
            .unwrap()
            .set_modified(old)
            .unwrap();
        ws.transcribe("check", "a.kl1", "ok", &[]);
        assert!(std::fs::metadata(&path).map_or(0, |m| m.len()) < 1000, "rotated");
        assert!(!path.with_extension("lock").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
