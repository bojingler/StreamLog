//! `--write channel=target` of `run` and `ref run` (docs/reference/files.md, *Sets written to
//! files*): the values a program sends on a channel go to a file, or to standard output as
//! rows, instead of the line `c!v`. The text is `streamlog_syntax::write`'s; this module
//! takes the options, checks them against the program before it runs, and writes.

use crate::runs::Output;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::PathBuf;
use streamlog_core::{Label, Program, Symbol, Term, Ty};
use streamlog_syntax::data::{Encoding, Format, encode};
use streamlog_syntax::write::{Layout, Shape, rows_text, shape, value_json};

/// The status of a file that cannot be written (sysexits' `EX_CANTCREAT`): the tool's, not
/// the run's.
pub const EX_CANTCREAT: i32 = 73;

/// The options of writing, as given.
#[derive(Default, Debug)]
pub struct Spec {
    writes: Vec<(String, String)>,
    formats: BTreeMap<String, String>,
    encodings: BTreeMap<String, String>,
    decimals: BTreeMap<String, String>,
    append: bool,
    crlf: bool,
    /// `--io json`: the events and inputs of the run as JSON lines (`runs::JsonOut`).
    pub json: bool,
    /// `--inputs eager`: inputs offered whenever a task receives, not only at quiescence.
    pub eager: bool,
    /// `--allow-env`: the module `host` may read environment variables.
    pub allow_env: bool,
    /// `--seed n`: the seed of the host's random numbers.
    pub seed: Option<u64>,
    /// The arguments after `--`, for the module `host`.
    pub args: Vec<String>,
    /// `--allow-read path` and `--allow-write path`: where the module `host` may read and write.
    pub read: Vec<crate::host::Grant>,
    pub write: Vec<crate::host::Grant>,
    /// `--allow-listen address:port` and `--allow-connect host:port`: where the module `host`
    /// may listen and connect to; `--max-connections n`: how many it may have open.
    pub listen: Vec<crate::net::Address>,
    pub connect: Vec<crate::net::Address>,
    pub max_connections: Option<usize>,
}

impl Spec {
    /// The input of a run from standard input, as the options say, and the host of a
    /// program that includes the module `host`.
    pub fn feed(&self, prog: &streamlog_core::Program) -> crate::runs::Feed<'static> {
        let granted = || crate::host::HostConfig {
            args: self.args.clone(),
            clock: true,
            random: true,
            allow_env: self.allow_env,
            seed: self.seed,
            read: self.read.clone(),
            write: self.write.clone(),
            listen: self.listen.clone(),
            connect: self.connect.clone(),
            max_connections: self.max_connections,
        };
        let includes = prog.ext_payload(&crate::host::out_channel()).is_some();
        let host = includes.then(|| crate::host::Served::Machine(granted()));
        // Standard input on a thread of its own, so that eager inputs, the host and a request
        // to end the run do not wait for a line; the iterator of lines is empty.
        crate::runs::Feed {
            lines: Box::new(std::iter::empty()),
            json: self.json,
            queue: Some(crate::arrivals::Arrivals::of_stdin()),
            eager: self.eager,
            host,
        }
    }
}

fn pair<'a>(option: &str, value: Option<&'a str>) -> Result<(String, &'a str), String> {
    let value = value.ok_or(format!("{option} needs a value, channel=…"))?;
    let (c, v) = value.split_once('=').ok_or(format!("{option} takes channel=…, not `{value}`"))?;
    if c.is_empty() || v.is_empty() {
        return Err(format!("{option} takes channel=…, not `{value}`"));
    }
    Ok((c.to_string(), v))
}

/// Takes the options of the boundary out of `args`: `--write c=target`, `--format c=f`,
/// `--encoding c=e`, `--decimals c=n`, `--append`, `--crlf`, `--io text|json`,
/// `--inputs quiescent|eager`, and for the module `host` `--allow-env`, `--allow-read path`,
/// `--allow-write dir`, `--allow-listen a:p`, `--allow-connect h:p`, `--max-connections n`,
/// `--seed n` and the arguments after `--`. The other options are returned in order.
pub fn take(args: &[&str]) -> Result<(Vec<String>, Spec), String> {
    let mut spec = Spec::default();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let option = args[i];
        match option {
            "--write" | "--format" | "--encoding" | "--decimals" => {
                i += 1;
                let (c, v) = pair(option, args.get(i).copied())?;
                let map = match option {
                    "--write" => {
                        if spec.writes.iter().any(|(w, _)| *w == c) {
                            return Err(format!("--write names the channel `{c}` twice"));
                        }
                        spec.writes.push((c, v.to_string()));
                        i += 1;
                        continue;
                    }
                    "--format" => &mut spec.formats,
                    "--encoding" => &mut spec.encodings,
                    _ => &mut spec.decimals,
                };
                if map.insert(c.clone(), v.to_string()).is_some() {
                    return Err(format!("{option} names the channel `{c}` twice"));
                }
            }
            "--append" => spec.append = true,
            "--crlf" => spec.crlf = true,
            "--io" => {
                i += 1;
                spec.json = match args.get(i).copied() {
                    Some("json") => true,
                    Some("text") => false,
                    Some(other) => {
                        return Err(format!(
                            "`{other}` is no form of input and output; the forms are text, json"
                        ));
                    }
                    None => return Err("--io needs a value, text or json".into()),
                };
            }
            "--allow-env" => spec.allow_env = true,
            "--allow-read" | "--allow-write" => {
                i += 1;
                let path = args.get(i).ok_or(format!("{option} needs a value, a file or a directory"))?;
                let write = option == "--allow-write";
                let grant = crate::host::Grant::of(path, write).map_err(|why| format!("{option}: {why}"))?;
                if write { spec.write.push(grant) } else { spec.read.push(grant) }
            }
            "--allow-listen" | "--allow-connect" => {
                i += 1;
                let address = args.get(i).ok_or(format!("{option} needs a value, host:port"))?;
                let grant = crate::net::Address::grant(address).map_err(|why| format!("{option}: {why}"))?;
                if option == "--allow-listen" { spec.listen.push(grant) } else { spec.connect.push(grant) }
            }
            "--max-connections" => {
                i += 1;
                spec.max_connections = match args.get(i).map(|s| s.parse::<usize>()) {
                    Some(Ok(n)) if n > 0 => Some(n),
                    _ => return Err("--max-connections takes a whole number, at least 1".into()),
                };
            }
            "--seed" => {
                i += 1;
                spec.seed = match args.get(i).map(|s| s.parse::<u64>()) {
                    Some(Ok(n)) => Some(n),
                    Some(Err(_)) => {
                        return Err(format!("--seed takes a whole number from 0 to {}", u64::MAX));
                    }
                    None => return Err("--seed needs a value, a whole number".into()),
                };
            }
            // Everything after `--` is for the program (the module `host`).
            "--" => {
                spec.args = args[i + 1..].iter().map(|s| s.to_string()).collect();
                break;
            }
            "--inputs" => {
                i += 1;
                spec.eager = match args.get(i).copied() {
                    Some("eager") => true,
                    Some("quiescent") => false,
                    Some(other) => {
                        return Err(format!(
                            "`{other}` is no way of reading inputs; the ways are quiescent, eager"
                        ));
                    }
                    None => return Err("--inputs needs a value, quiescent or eager".into()),
                };
            }
            other => rest.push(other.to_string()),
        }
        i += 1;
    }
    for (option, map) in
        [("--format", &spec.formats), ("--encoding", &spec.encodings), ("--decimals", &spec.decimals)]
    {
        if let Some(c) = map.keys().find(|c| !spec.writes.iter().any(|(w, _)| w == *c)) {
            return Err(format!("{option} names `{c}`, which no --write names"));
        }
    }
    Ok((rest, spec))
}

/// One channel written: where, in what format and encoding, and what its values are.
struct Target {
    /// The file, or standard output.
    path: Option<PathBuf>,
    format: Format,
    encoding: Encoding,
    layout: Layout,
    shape: Shape,
    ty: Ty,
    /// The sets written so far.
    sent: Cell<usize>,
}

/// An [`Output`] that writes the channels of `--write` and passes everything else on.
pub struct Writing<'a> {
    inner: &'a dyn Output,
    prog: &'a Program,
    targets: BTreeMap<Symbol, Target>,
    trace: bool,
    append: bool,
    crlf: bool,
}

impl Spec {
    /// The writer for `prog`, after checking every option against it: the channel is an
    /// environment channel, its values have a shape the format holds, the format and the
    /// encoding are known, `--append` is not asked of a JSON file. Errors are wrong usage.
    pub fn resolve<'a>(
        &self,
        prog: &'a Program,
        inner: &'a dyn Output,
        trace: bool,
    ) -> Result<Writing<'a>, String> {
        let mut targets = BTreeMap::new();
        for (c, target) in &self.writes {
            let channel = Symbol::new(c);
            let Some(payload) = prog.ext_payload(&channel) else {
                return Err(format!("--write names `{c}`, which is no environment channel of the program"));
            };
            let path = (target != "-").then(|| PathBuf::from(target));
            let format = match self.formats.get(c) {
                Some(f) => Format::parse(f)
                    .ok_or(format!("`{f}` is no format; the formats are {}", Format::NAMES))?,
                None if path.is_none() => Format::Tsv,
                None => Format::of_path(target).ok_or(format!(
                    "the extension of `{target}` names no format ({}); name one with --format {c}=…",
                    Format::EXTENSIONS
                ))?,
            };
            if self.append && format == Format::Json && path.is_some() {
                return Err(format!(
                    "--append keeps every set, and a JSON file holds one value: write `{c}` to a .jsonl file, or without --append"
                ));
            }
            let encoding = match self.encodings.get(c) {
                Some(e) => Encoding::parse(e)
                    .ok_or(format!("`{e}` is no encoding; the encodings are {}", Encoding::NAMES))?,
                None => Encoding::Utf8,
            };
            let decimals = match self.decimals.get(c) {
                Some(n) => Some(
                    n.parse::<usize>()
                        .ok()
                        .filter(|n| *n <= 1000)
                        .ok_or(format!("--decimals {c}={n}: the places are a number from 0 to 1000"))?,
                ),
                None => None,
            };
            let shape = shape(prog, payload, format).map_err(|why| format!("--write {c}={target}: {why}"))?;
            targets.insert(
                channel,
                Target {
                    path,
                    format,
                    encoding,
                    layout: Layout { decimals },
                    shape,
                    ty: payload.clone(),
                    sent: Cell::new(0),
                },
            );
        }
        Ok(Writing { inner, prog, targets, trace, append: self.append, crlf: self.crlf })
    }
}

impl Writing<'_> {
    /// Writes a value sent on a written channel, or ends the process with
    /// [`EX_CANTCREAT`] if the file cannot be written.
    fn write(&self, channel: &Symbol, target: &Target, value: &Term) {
        let text = match &target.shape {
            Shape::Rows(columns) => rows_text(value, columns, target.format, target.layout),
            Shape::Value => {
                let (prog, ty, layout) = (self.prog, &target.ty, target.layout);
                streamlog_core::deep(|| value_json(prog, value, ty, layout))
            }
        };
        let text = match text {
            Ok(t) => t,
            Err(why) => {
                self.inner
                    .diagnostic(&format!("streamlog: the value on `{channel}` cannot be written: {why}\n"));
                std::process::exit(EX_CANTCREAT);
            }
        };
        let mut text = if self.crlf { text.replace('\n', "\r\n") } else { text };
        let first = target.sent.get() == 0;
        let result = match &target.path {
            None => {
                // Sets one after the other on standard output, a blank line between two: read
                // back as a table, they are the union.
                if !first && target.format != Format::Json {
                    text.insert_str(0, if self.crlf { "\r\n" } else { "\n" });
                }
                let mark = first && target.encoding != Encoding::Utf8;
                self.inner.flush();
                let mut out = std::io::stdout().lock();
                out.write_all(&encode(&text, target.encoding, mark)).and_then(|_| out.flush())
            }
            Some(path) if self.append => {
                let empty = std::fs::metadata(path).map(|m| m.len() == 0).unwrap_or(true);
                let mark = empty && target.encoding != Encoding::Utf8;
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .and_then(|mut f| f.write_all(&encode(&text, target.encoding, mark)))
            }
            Some(path) => {
                // Replaced whole: to a file beside it, renamed over it.
                let name = path.file_name().map(|f| f.to_string_lossy().to_string()).unwrap_or_default();
                let tmp = path.with_file_name(format!(".{name}.{}.streamlog-tmp", std::process::id()));
                let bytes = encode(&text, target.encoding, target.encoding != Encoding::Utf8);
                std::fs::write(&tmp, bytes).and_then(|_| std::fs::rename(&tmp, path)).inspect_err(|_| {
                    let _ = std::fs::remove_file(&tmp);
                })
            }
        };
        if let Err(e) = result {
            let place =
                target.path.as_ref().map_or("standard output".to_string(), |p| format!("`{}`", p.display()));
            self.inner
                .diagnostic(&format!("streamlog: cannot write {place} for the channel `{channel}`: {e}\n"));
            std::process::exit(EX_CANTCREAT);
        }
        target.sent.set(target.sent.get() + 1);
    }
}

impl Output for Writing<'_> {
    fn line(&self, line: &str) {
        self.inner.line(line);
    }

    fn diagnostic(&self, text: &str) {
        self.inner.diagnostic(text);
    }

    fn flush(&self) {
        self.inner.flush();
    }

    fn event(&self, label: &Label) {
        self.inner.event(label);
    }

    fn send(&self, label: &Label) {
        match label {
            Label::Out(c, v) if self.targets.contains_key(c) => {
                self.write(c, &self.targets[c], v);
                if self.trace {
                    self.inner.event(label);
                }
            }
            _ => self.inner.send(label),
        }
    }
}
