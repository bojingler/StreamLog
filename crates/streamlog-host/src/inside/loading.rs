//! Loading a program for the command line and for the server (`streamlog mcp`): read,
//! parse, check and elaborate, with the messages as data (docs/syntax.md, *Diagnostics*).
//! The command line prints them; the server returns them.
//!
//! Every file is read through a closure, the root as well as each file an include line
//! leads to, so that the server can keep reads inside its directory, give the text of a
//! file being edited from memory, and note what it read.

use std::io;
use std::path::Path;
use streamlog_check::elaborate;
use streamlog_core::Program;
use streamlog_syntax::{
    Diag, LoadedWith, Parsed, QUERY_FILE, Syntax, excerpt, has_initial_process, load_keeping, load_with,
    module_source,
};

/// A message about a program: where it stands, its text, and the line of the source.
#[derive(Clone, Debug)]
pub struct Message {
    /// The file, as the command line names it: the path of the root, an included file, a
    /// module of the library (`<listkit>`), or the query (`<query>`).
    pub file: String,
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub text: String,
    /// The line of the source with a mark under the column (`excerpt`).
    pub source: Option<String>,
}

impl Message {
    /// The message as the command line prints it: `file:line:col: text`, then the line.
    pub fn shown(&self) -> String {
        let head = match (self.line, self.col) {
            (Some(line), Some(col)) => format!("{}:{line}:{col}: {}", self.file, self.text),
            _ => format!("{}: {}", self.file, self.text),
        };
        match &self.source {
            Some(lines) => format!("{head}\n{lines}"),
            None => head,
        }
    }
}

/// A program that loaded: the program that runs, the variables of the query it was asked,
/// and the warnings.
pub struct Loaded {
    pub program: Program,
    pub vars: Vec<String>,
    pub warnings: Vec<Message>,
}

/// Why a program did not load.
pub enum Failure {
    /// The root file could not be read.
    Unreadable(String),
    /// The program, or the query, was refused: the messages, and the warnings of a program
    /// that the reader accepted and the checker refused.
    Rejected(Vec<Message>, Vec<Message>),
}

/// How files are read: the command line reads them from the disk ([`from_disk`]); the
/// server keeps reads inside its directory and notes them.
pub type Reader<'r> = dyn FnMut(&Path) -> io::Result<String> + Send + 'r;

/// The text of a file of the program by the name a message gives it.
fn source_of(
    file: &str,
    root: &str,
    query: Option<&str>,
    read: &mut dyn FnMut(&Path) -> io::Result<String>,
) -> Option<String> {
    if file.is_empty() {
        Some(root.to_string())
    } else if file == QUERY_FILE {
        query.map(str::to_string)
    } else if let Some(module) = file.strip_prefix('<').and_then(|f| f.strip_suffix('>')) {
        module_source(module).map(str::to_string)
    } else {
        read(Path::new(file)).ok()
    }
}

/// Loads, checks and elaborates the program whose root file is `path`, asked `query` if
/// there is one; every file is read with `read`.
pub fn load(path: &str, query: Option<&str>, read: &mut Reader<'_>) -> Result<Loaded, Failure> {
    let src = read(Path::new(path)).map_err(|e| Failure::Unreadable(format!("{path}: {e}")))?;
    let loaded = load_with(&src, Syntax::of_path(path), Some(Path::new(path)), query, read);
    checked(loaded, path, &src, query, read)
}

/// As [`load`], with the text of the root given, and with what [`ask`] needs. Messages call the root
/// `name`; `at` is where the files it includes are looked for: without it, it can include modules of the
/// library only. A text without an initial process gets one that does nothing: it can be asked.
pub fn load_text(
    name: &str,
    src: &str,
    syntax: Syntax,
    at: Option<&Path>,
) -> Result<(Loaded, Parsed), Failure> {
    let mut kept = None;
    // After the text, so that every place in it stays.
    let main = match syntax {
        _ if has_initial_process(src, syntax) => "",
        Syntax::Formal => "\nmain = 0\n",
        Syntax::Kl1 => "\nmain :- true.\n",
    };
    let text = format!("{src}{main}");
    let loaded = load_keeping(&text, syntax, at, None, &mut from_disk, Some(&mut kept));
    let loaded = checked(loaded, name, src, None, &mut from_disk)?;
    Ok((loaded, kept.expect("a program that was read has its files")))
}

/// The `program` that was read from these files, asked a query: its own tables serve, and nothing is
/// read.
pub fn ask(program: &Program, parsed: &Parsed, query: &str) -> Result<Loaded, Failure> {
    // Every message is about the query: the program has none.
    let mut none = |_: &Path| Err(io::ErrorKind::NotFound.into());
    let mut loaded = checked(parsed.ask(query), "", "", Some(query), &mut none)?;
    for (name, rows) in &program.tables {
        loaded.program.tables.insert(name.clone(), rows.clone());
    }
    Ok(loaded)
}

/// Checks and elaborates what the reader made of the program whose root is `path`, with the text `src`.
fn checked(
    loaded: LoadedWith,
    path: &str,
    src: &str,
    query: Option<&str>,
    read: &mut Reader<'_>,
) -> Result<Loaded, Failure> {
    let message = |d: &Diag, read: &mut dyn FnMut(&Path) -> io::Result<String>| {
        let file = d.file.clone().unwrap_or_default();
        let source = d.pos.and_then(|pos| excerpt(&source_of(&file, src, query, read)?, pos.line, pos.col));
        Message {
            file: if file.is_empty() { path.to_string() } else { file },
            line: d.pos.map(|p| p.line),
            col: d.pos.map(|p| p.col),
            text: d.msg.clone(),
            source,
        }
    };
    let (mut program, vars, warnings) = match loaded {
        Ok(loaded) => loaded,
        Err(diags) => {
            return Err(Failure::Rejected(diags.iter().map(|d| message(d, read)).collect(), Vec::new()));
        }
    };
    let warnings: Vec<Message> = warnings.iter().map(|d| message(d, read)).collect();
    let sources = program.sources.clone();
    if let Err(errors) = elaborate(&mut program) {
        let messages = errors
            .iter()
            .map(|e| match sources.spot_at(&e.place, e.at.as_ref()) {
                // The message stands at the action or atom it is about, or else at the place
                // it names, with the line where that begins.
                Some(spot) => {
                    let file = if spot.file.is_empty() { path.to_string() } else { spot.file.clone() };
                    let source = source_of(&spot.file, src, query, read)
                        .and_then(|text| excerpt(&text, spot.line, spot.col));
                    Message { file, line: Some(spot.line), col: Some(spot.col), text: e.to_string(), source }
                }
                // A message about a declaration of an included file names that file.
                None => Message {
                    file: sources.file_of(&e.place).unwrap_or(path).to_string(),
                    line: None,
                    col: None,
                    text: e.to_string(),
                    source: None,
                },
            })
            .collect();
        return Err(Failure::Rejected(messages, warnings));
    }
    Ok(Loaded { program, vars, warnings })
}

/// Reads a file from the file system: what the command line does.
pub fn from_disk(path: &Path) -> io::Result<String> {
    streamlog_syntax::read_source(path)
}
