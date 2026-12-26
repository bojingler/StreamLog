use crate::inside::Compiled;
use crate::inside::loading::{self, Failure};
use crate::{Answers, Error, Message, Options, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};
use streamlog_check::{Checker, Delta, Gamma};
use streamlog_core::{Ctor, Symbol, Term, Ty};
use streamlog_syntax::write::{Layout, json_value_text, value_json};
use streamlog_syntax::{Parsed, has_initial_process, parse_written_value};

/// The two syntaxes of the language.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum Syntax {
    /// The notation of the specification, as in files whose name ends in `.sl`.
    Formal,
    /// The KL1-flavoured syntax, as in files whose name ends in `.kl1`.
    Kl1,
}

/// A program: read, checked, and ready to run as often as you like.
///
/// A copy is another handle to the same program, and threads may share one. A program without an initial process
/// (`main`) can be asked queries, and not started.
///
/// ```
/// use streamlog_host::{Program, Syntax};
///
/// let program = Program::from_text(":- ext out : ch(int). main :- out ! 6 * 7.", Syntax::Kl1)?;
/// assert_eq!(program.start(Default::default())?.events().count(), 2); // out!42, and the end
///
/// let wrong = Program::from_text("main :- out ! 1.", Syntax::Kl1).unwrap_err();
/// assert!(wrong.to_string().starts_with("<program>:1:9: "));
/// # Ok::<(), streamlog_host::Error>(())
/// ```
#[derive(Clone)]
pub struct Program(Arc<Inner>);

struct Inner {
    checked: streamlog_core::Program,
    warnings: Vec<Message>,
    /// Whether it has an initial process.
    starts: bool,
    /// What messages call it.
    name: String,
    /// Its files as parsed, for the queries that are asked of it; none for a program of the command line.
    parsed: Option<Parsed>,
    /// Compiled for each device that a run has named, and for the runs that named none.
    compiled: Mutex<BTreeMap<Option<String>, Compiled>>,
}

fn rejected(failure: Failure) -> Error {
    match failure {
        Failure::Unreadable(why) => Error::Unreadable(why),
        Failure::Rejected(messages, _) => Error::Rejected(messages.into_iter().map(Message::of).collect()),
    }
}

impl Program {
    /// Reads and checks the program in this file, with the files it includes. The name of the file tells its
    /// syntax: `.kl1`, or else the formal one.
    pub fn from_file(path: impl AsRef<Path>) -> Result<Program, Error> {
        let path = path.as_ref();
        let name = path.to_str().ok_or_else(|| {
            Error::Unreadable(format!("{}: the name of the file is not UTF-8", path.display()))
        })?;
        let text =
            streamlog_syntax::read_source(path).map_err(|e| Error::Unreadable(format!("{name}: {e}")))?;
        Program::read_from(name, &text, streamlog_syntax::Syntax::of_path(name), Some(path))
    }

    /// Checks the program in this text. It may include modules of the standard library, and no files.
    pub fn from_text(text: &str, syntax: Syntax) -> Result<Program, Error> {
        let syntax = match syntax {
            Syntax::Formal => streamlog_syntax::Syntax::Formal,
            Syntax::Kl1 => streamlog_syntax::Syntax::Kl1,
        };
        Program::read_from("<program>", text, syntax, None)
    }

    fn read_from(
        name: &str,
        text: &str,
        syntax: streamlog_syntax::Syntax,
        at: Option<&Path>,
    ) -> Result<Program, Error> {
        let (loaded, parsed) = loading::load_text(name, text, syntax, at).map_err(rejected)?;
        Ok(Program(Arc::new(Inner {
            checked: loaded.program,
            warnings: loaded.warnings.into_iter().map(Message::of).collect(),
            starts: has_initial_process(text, syntax),
            name: name.into(),
            parsed: Some(parsed),
            compiled: Mutex::default(),
        })))
    }

    /// A program that the command line has loaded, for its runs.
    pub(crate) fn of(checked: streamlog_core::Program, name: &str) -> Program {
        Program(Arc::new(Inner {
            checked,
            warnings: Vec::new(),
            starts: true,
            name: name.into(),
            parsed: None,
            compiled: Mutex::default(),
        }))
    }

    /// The warnings of the checker: what is allowed and probably not meant.
    pub fn warnings(&self) -> &[Message] {
        &self.0.warnings
    }

    /// Does now what the first [`Program::start`] on a device does otherwise: compiles the program, and computes the
    /// relations of its bulk queries on that device. Only the first time takes long.
    pub fn prepare(&self, options: &Options) -> Result<(), Error> {
        self.compiled(options.device.as_deref()).map(|_| ())
    }

    /// Asks the program a query, as `streamlog query` does: written as after `once`, in the syntax of the program.
    /// It is asked of the program as it was read, whatever has become of its files.
    ///
    /// ```
    /// use streamlog_host::{Program, Syntax};
    ///
    /// let family = Program::from_text(
    ///     ":- table parent(-string, -string) = {(\"ann\", \"bob\"), (\"bob\", \"cid\")}.
    ///      :- pred ancestor(-string, -string).
    ///      ancestor(X, Y) :- parent(X, Y).
    ///      ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).",
    ///     Syntax::Kl1,
    /// )?;
    /// let found: Vec<String> = family.ask("ancestor(\"ann\", Who)")?.map(|a| a.to_string()).collect();
    /// assert_eq!(found, ["Who = \"bob\"", "Who = \"cid\""]);
    /// # Ok::<(), streamlog_host::Error>(())
    /// ```
    pub fn ask(&self, query: &str) -> Result<Answers, Error> {
        let parsed = self.0.parsed.as_ref().expect("a program that a host read has its files");
        let loaded = loading::ask(&self.0.checked, parsed, query).map_err(rejected)?;
        Answers::of(streamlog_pim::load_asked(&loaded.program).map_err(Error::Unready)?, loaded.vars)
    }

    /// Reads a value as a program writes it, at the type of an environment channel: `{b,c}`, `pair(42,done)`,
    /// `[1,2]`, `-1/2`.
    pub fn read(&self, channel: &str, text: &str) -> Result<Value, Error> {
        let (_, ty) = self.channel(channel)?;
        let checked = &self.0.checked;
        let value = parse_written_value(checked, text).map_err(|d| Error::WrongValue(d.to_string()))?;
        // As written: `4/2` is a value of a channel of rationals and not of one of integers (§1.2).
        Checker::new(checked).check(&Gamma::new(), &Delta::new(), &value, ty).map_err(|why| {
            Error::WrongValue(format!(
                "`{channel}` carries {ty}, and `{text}` is not a value of that type: {why}"
            ))
        })?;
        Ok(Value(value.strip()))
    }

    /// Reads a value from JSON, at the type of an environment channel, as `streamlog run --io json` does.
    pub fn read_json(&self, channel: &str, json: &str) -> Result<Value, Error> {
        let (_, ty) = self.channel(channel)?;
        let text = streamlog_core::deep(|| {
            let (json, _) = streamlog_syntax::data::parse_json(json.trim(), 0).map_err(|d| d.to_string())?;
            json_value_text(&self.0.checked, &json, ty)
        });
        self.read(channel, &text.map_err(Error::WrongValue)?)
    }

    /// Writes a value of the type of an environment channel as JSON, on one line, as `streamlog run --io json`
    /// does.
    ///
    /// ```
    /// use streamlog_host::{Program, Syntax, Value};
    ///
    /// let text = ":- ext out : ch(list(rat)). main :- out ! [1, 1/3].";
    /// let program = Program::from_text(text, Syntax::Kl1)?;
    /// let value = program.read("out", "[1,1/3]")?;
    /// assert_eq!(program.to_json("out", &value)?, r#"[1, {"rat": "1/3"}]"#);
    /// assert_eq!(program.read_json("out", r#"[1, {"rat": "1/3"}]"#)?, value);
    /// # Ok::<(), streamlog_host::Error>(())
    /// ```
    pub fn to_json(&self, channel: &str, value: &Value) -> Result<String, Error> {
        let (_, ty) = self.channel(channel)?;
        let text = streamlog_core::deep(|| value_json(&self.0.checked, &value.0, ty, Layout::default()));
        text.map(|t| t.trim_end().to_string()).map_err(Error::WrongValue)
    }

    /// A constructor of the program applied to its arguments, none for a constant. Whether they have the types it
    /// wants is looked at when the value is offered.
    ///
    /// ```
    /// use streamlog_host::{Program, Syntax};
    ///
    /// let text = ":- data shape = circle(int) | empty. :- ext out : ch(shape). main :- out ! circle(2).";
    /// let program = Program::from_text(text, Syntax::Kl1)?;
    /// assert_eq!(program.construct("circle", [2.into()])?.to_string(), "circle(2)");
    /// assert!(program.construct("square", []).is_err());
    /// # Ok::<(), streamlog_host::Error>(())
    /// ```
    pub fn construct(&self, name: &str, arguments: impl IntoIterator<Item = Value>) -> Result<Value, Error> {
        let arguments: Vec<Term> = arguments.into_iter().map(|value| value.0).collect();
        let alternatives = self.0.checked.datas.iter().flat_map(|d| d.alts.iter().enumerate());
        let Some((idx, (name, fields))) = alternatives.into_iter().find(|(_, (c, _))| c.as_str() == name)
        else {
            return Err(Error::WrongValue(format!("`{name}` is no constructor of the program")));
        };
        if fields.len() != arguments.len() {
            return Err(Error::WrongValue(format!(
                "`{name}` takes {} arguments, and is given {}",
                fields.len(),
                arguments.len()
            )));
        }
        let constructor = Ctor { name: name.clone(), idx: idx as u32 };
        Ok(Value(Term::Ctor(constructor, arguments.into())))
    }

    /// Whether it can be started.
    pub(crate) fn starts(&self) -> Result<(), Error> {
        if self.0.starts {
            return Ok(());
        }
        Err(Error::Unready(format!(
            "{}: the program has no initial process (`main`): it can be asked queries, and not started",
            self.0.name
        )))
    }

    pub(crate) fn checked(&self) -> &streamlog_core::Program {
        &self.0.checked
    }

    /// The environment channel of this name, and the type of its values.
    pub(crate) fn channel(&self, name: &str) -> Result<&(Symbol, Ty), Error> {
        let found = self.0.checked.ext.iter().find(|(c, _)| c.as_str() == name);
        found.ok_or_else(|| Error::NoChannel(name.into()))
    }

    /// The program compiled for a device: once, whoever asks first. Without one it is `cores`, by the engine that the
    /// runtime takes by itself, and what `cores` cannot do goes to the CPU without a word, since nobody asked.
    pub(crate) fn compiled(&self, device: Option<&str>) -> Result<Compiled, Error> {
        let key = device.map(str::to_string);
        let mut all = self.0.compiled.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(compiled) = all.get(&key) {
            return Ok(compiled.clone());
        }
        let program = &self.0.checked;
        let mut note = None;
        let compiled = if let Some(name) = device {
            let unusable = |why| Error::NoDevice(format!("the device `{name}` cannot be used: {why}"));
            if !streamlog_devices::known(name) {
                return Err(Error::NoDevice(format!("there is no device `{name}`")));
            }
            streamlog_devices::usable(name).map_err(unusable)?;
            let on_device = streamlog_core::deep(|| {
                streamlog_pim::load_with(program, &|rules| streamlog_devices::extensions(name, rules))
            });
            let code = match on_device {
                Ok(code) => code,
                Err(why) => {
                    note = Some(format!(
                        "the device `{name}` did not compute the extensions ({why}); they were computed on the CPU"
                    ));
                    streamlog_pim::load(program).map_err(Error::Unready)?
                }
            };
            let engine =
                streamlog_devices::engine(name, &code.extensions(), code.instances()).map_err(unusable)?;
            Compiled { code, engine, note }
        } else {
            let code = streamlog_pim::load(program).map_err(Error::Unready)?;
            Compiled { engine: code.default_engine(), code, note }
        };
        all.insert(key, compiled.clone());
        Ok(compiled)
    }
}

impl std::fmt::Debug for Program {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Program").field(&self.0.name).finish()
    }
}
