//! As much of YAML as the store files of OpenFGA use: mappings and lists by indentation, `[…]` and `{…}`, texts with and without quotes, and blocks of text after `|`.
//!
//! Everything else is refused with its line, and so is whatever two readers could take for two different things: a key that is there twice, a tab in the indentation.

use crate::model::{Wrong, wrong};

/// A value and the line in which it begins.
#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub line: usize,
    pub value: Value,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Nothing,
    /// Without quotes: it may be meant as a text, a number or a truth value.
    Plain(String),
    Quoted(String),
    /// The lines after `|`. The node has the number of the first of them.
    Block(String),
    /// Lines after `>`, which YAML makes one line of: a description. What they say is not kept, so nothing that matters may be written so.
    Folded,
    List(Vec<Node>),
    Map(Vec<Member>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Member {
    pub line: usize,
    pub key: String,
    pub value: Node,
}

impl Node {
    fn kind(&self) -> &'static str {
        match self.value {
            Value::Nothing => "nothing",
            Value::Plain(_) | Value::Quoted(_) => "a text",
            Value::Block(_) => "a block of text",
            Value::Folded => "a text after `>`, which is supported for descriptions only",
            Value::List(_) => "a list",
            Value::Map(_) => "a mapping",
        }
    }

    /// A text on one line.
    pub fn text(&self, what: &str) -> Result<&str, Wrong> {
        match &self.value {
            Value::Plain(text) | Value::Quoted(text) => Ok(text),
            _ => wrong(self.line, format!("`{what}` has to be a text, and here is {}", self.kind())),
        }
    }

    /// `true` or `false`, and not in quotes.
    pub fn truth(&self, what: &str) -> Result<bool, Wrong> {
        match &self.value {
            Value::Plain(text) if matches!(&text[..], "true" | "True" | "TRUE") => Ok(true),
            Value::Plain(text) if matches!(&text[..], "false" | "False" | "FALSE") => Ok(false),
            _ => wrong(self.line, format!("`{what}` has to be true or false")),
        }
    }

    /// The elements; none if there is nothing.
    pub fn list(&self, what: &str) -> Result<&[Node], Wrong> {
        match &self.value {
            Value::List(items) => Ok(items),
            Value::Nothing => Ok(&[]),
            _ => wrong(self.line, format!("`{what}` has to be a list, and here is {}", self.kind())),
        }
    }

    pub fn map(&self, what: &str) -> Result<&[Member], Wrong> {
        match &self.value {
            Value::Map(members) => Ok(members),
            _ => wrong(self.line, format!("`{what}` has to be a mapping, and here is {}", self.kind())),
        }
    }
}

/// Lists and mappings may lie in each other so deep.
const DEEPEST: usize = 32;

#[derive(Clone, Copy, Debug)]
struct Line<'a> {
    no: usize,
    indent: usize,
    /// Without the indentation, and without what comes before this item of a list.
    text: &'a str,
}

struct Reader<'a> {
    raw: Vec<&'a str>,
    lines: Vec<Line<'a>>,
    at: usize,
}

/// The value of a whole file.
pub fn parse(text: &str) -> Result<Node, Wrong> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let raw: Vec<&str> = text.lines().collect();
    let line = |(i, raw): (usize, &&'_ str)| {
        let text = raw.trim_start_matches(' ');
        (i + 1, raw.len() - text.len())
    };
    let places: Vec<(usize, usize)> = raw.iter().enumerate().map(line).collect();
    let lines = places.iter().zip(&raw).map(|(&(no, indent), raw)| Line {
        no,
        indent,
        text: raw[indent..].trim_end(),
    });
    let mut reader = Reader { lines: lines.collect(), raw, at: 0 };
    if reader.peek()?.is_some_and(|line| line.indent == 0 && without_comment(line.text) == "---") {
        reader.at += 1;
    }
    let node = match reader.peek()? {
        None => Node { line: 1, value: Value::Nothing },
        Some(line) => reader.block(line.indent, 0)?,
    };
    match reader.peek()? {
        None => Ok(node),
        Some(line) if matches!(line.text, "---" | "...") => {
            wrong(line.no, "more than one document in a file is not supported")
        }
        Some(line) => wrong(line.no, "this line belongs to nothing: look at its indentation"),
    }
}

/// The text without a comment at its end: that begins with a `#` after a blank, outside of quotes.
fn without_comment(text: &str) -> &str {
    let (mut quote, mut before, mut escaped) = (None, ' ', false);
    for (at, c) in text.char_indices() {
        match quote {
            Some('"') if escaped => escaped = false,
            Some('"') if c == '\\' => escaped = true,
            Some(q) if c == q => quote = None,
            Some(_) => {}
            None if c == '#' && matches!(before, ' ' | '\t') => return text[..at].trim_end(),
            // A quote within a word is a character like others.
            None if matches!(c, '"' | '\'') && matches!(before, ' ' | '\t' | '[' | '{' | ',' | ':') => {
                quote = Some(c);
            }
            None => {}
        }
        before = c;
    }
    text.trim_end()
}

fn is_item(text: &str) -> bool {
    text == "-" || text.starts_with("- ")
}

impl<'a> Reader<'a> {
    /// The next line that says something.
    fn peek(&mut self) -> Result<Option<Line<'a>>, Wrong> {
        while let Some(line) = self.lines.get(self.at) {
            if !line.text.is_empty() && !line.text.starts_with('#') {
                if line.text.starts_with('\t') {
                    return wrong(line.no, "a tab in the indentation");
                }
                return Ok(Some(*line));
            }
            self.at += 1;
        }
        Ok(None)
    }

    /// What begins at the next line, which is indented so far.
    fn block(&mut self, indent: usize, depth: usize) -> Result<Node, Wrong> {
        let line = self.lines[self.at];
        if depth > DEEPEST {
            return wrong(line.no, format!("more than {DEEPEST} lists and mappings in each other"));
        }
        if is_item(line.text) {
            self.list(indent, depth)
        } else if key(line)?.is_some() {
            self.map(indent, depth)
        } else {
            self.at += 1;
            self.inline(line.no, line.text)
        }
    }

    fn list(&mut self, indent: usize, depth: usize) -> Result<Node, Wrong> {
        let (first, mut items) = (self.lines[self.at].no, Vec::new());
        while let Some(line) = self.peek()? {
            if line.indent != indent || !is_item(line.text) {
                break;
            }
            let rest = line.text[1..].trim_start_matches(' ');
            if without_comment(rest).is_empty() || rest.starts_with('#') {
                self.at += 1;
                items.push(self.below(line.no, indent, depth)?);
            } else if rest.starts_with(['|', '>']) {
                items.push(self.literal(line.no, indent, rest)?);
            } else {
                // The rest of the line is a line of its own, indented as far as it stands.
                let indent = indent + line.text.len() - rest.len();
                self.lines[self.at] = Line { no: line.no, indent, text: rest };
                items.push(self.block(indent, depth + 1)?);
            }
        }
        self.ends(indent)?;
        Ok(Node { line: first, value: Value::List(items) })
    }

    fn map(&mut self, indent: usize, depth: usize) -> Result<Node, Wrong> {
        let first = self.lines[self.at].no;
        let mut members: Vec<Member> = Vec::new();
        while let Some(line) = self.peek()? {
            if line.indent != indent || is_item(line.text) {
                break;
            }
            let Some((key, rest)) = key(line)? else {
                if indent == 0 && matches!(line.text, "---" | "...") {
                    break;
                }
                return wrong(line.no, "expected a key with `:` after it");
            };
            if members.iter().any(|member| member.key == key) {
                return wrong(line.no, format!("the key `{key}` is there twice"));
            }
            let value = if without_comment(rest).is_empty() || rest.starts_with('#') {
                self.at += 1;
                match self.peek()? {
                    // The items of a list may stand as far left as the key that it belongs to.
                    Some(next) if next.indent == indent && is_item(next.text) => {
                        self.list(indent, depth + 1)?
                    }
                    _ => self.below(line.no, indent, depth)?,
                }
            } else if rest.starts_with(['|', '>']) {
                self.literal(line.no, indent, rest)?
            } else {
                self.at += 1;
                self.inline(line.no, rest)?
            };
            members.push(Member { line: line.no, key, value });
        }
        self.ends(indent)?;
        Ok(Node { line: first, value: Value::Map(members) })
    }

    /// What is indented further than this, or nothing.
    fn below(&mut self, line: usize, indent: usize, depth: usize) -> Result<Node, Wrong> {
        match self.peek()? {
            Some(next) if next.indent > indent => self.block(next.indent, depth + 1),
            _ => Ok(Node { line, value: Value::Nothing }),
        }
    }

    /// After a list or a mapping nothing may be indented further than it is.
    fn ends(&mut self, indent: usize) -> Result<(), Wrong> {
        match self.peek()? {
            Some(line) if line.indent > indent => wrong(
                line.no,
                "this line belongs to nothing: look at its indentation, and put a text on one line",
            ),
            _ => Ok(()),
        }
    }

    /// The lines after `|`, which are indented further than the key.
    fn literal(&mut self, line: usize, indent: usize, header: &str) -> Result<Node, Wrong> {
        let folded = match without_comment(header) {
            "|" | "|-" | "|+" => false,
            ">" | ">-" | ">+" => true,
            _ => {
                return wrong(
                    line,
                    format!("`{header}` is not supported: only `|` or `>` before a block of text"),
                );
            }
        };
        // Counted from the line of the key, whose number is its place in `raw` plus one.
        let rest = &self.raw[line..];
        let indented = |raw: &str| raw.len() - raw.trim_start_matches(' ').len();
        let inner = rest.iter().find(|raw| !raw.trim().is_empty()).map_or(0, |raw| indented(raw));
        let more =
            rest.iter().take_while(|raw| raw.trim().is_empty() || (inner > indent && indented(raw) >= inner));
        let text: Vec<&str> = more.map(|raw| raw.get(inner..).unwrap_or("")).collect();
        self.at = line + text.len();
        let value = if folded { Value::Folded } else { Value::Block(text.join("\n")) };
        Ok(Node { line: line + 1, value })
    }

    /// A value on this line; what is in brackets may go on in the lines after it.
    fn inline(&mut self, line: usize, text: &str) -> Result<Node, Wrong> {
        let mut text = without_comment(text).to_string();
        loop {
            let mut flow = Flow { text: &text, at: 0, line };
            match flow.value(false, 0) {
                Ok(value) => {
                    flow.blanks();
                    return match flow.rest() {
                        "" => Ok(Node { line, value }),
                        rest => wrong(line, format!("`{rest}` after the end of the value")),
                    };
                }
                Err(Stop::Wrong(why)) => return Err(why),
                Err(Stop::Short) => match self.peek()? {
                    Some(next) => {
                        self.at += 1;
                        text = format!("{text} {}", without_comment(next.text));
                    }
                    None => return wrong(line, "a bracket without its end"),
                },
            }
        }
    }
}

/// The key at the beginning of the line and what comes after its colon, if the line is part of a mapping.
fn key<'a>(line: Line<'a>) -> Result<Option<(String, &'a str)>, Wrong> {
    let text = line.text;
    if text.starts_with(['"', '\'']) {
        let mut flow = Flow { text, at: 0, line: line.no };
        let Ok(Value::Quoted(key)) = flow.value(false, 0) else { return Ok(None) };
        return Ok(match flow.rest().strip_prefix(':') {
            Some(rest) if rest.is_empty() || rest.starts_with(' ') => Some((key, rest.trim_start())),
            _ => None,
        });
    }
    if text.starts_with(['[', '{', '|', '>']) {
        return Ok(None);
    }
    let plain = without_comment(text);
    let (key, rest) = match plain.find(": ") {
        Some(at) => (&text[..at], text[at + 1..].trim_start()),
        None => match plain.strip_suffix(':') {
            Some(key) => (key, ""),
            None => return Ok(None),
        },
    };
    unusual(key, line.no)?;
    Ok(Some((key.trim_end().to_string(), rest)))
}

/// Signs at the beginning of a text that have a meaning in YAML which is not known here.
fn unusual(text: &str, line: usize) -> Result<(), Wrong> {
    match text.chars().next() {
        Some(c @ ('&' | '*' | '!' | '%' | '@' | '`' | '|' | '>' | ']' | '}' | ',' | '#')) => wrong(
            line,
            format!(
                "`{c}` at the beginning of a text is not supported; put the text in quotes if it is meant"
            ),
        ),
        Some('?' | '-' | ':') if text.len() == 1 || text[1..].starts_with(' ') => {
            wrong(line, format!("`{text}` is not supported here"))
        }
        _ if text == "<<" => wrong(line, "`<<` is not supported"),
        _ => Ok(()),
    }
}

/// A value on one line.
struct Flow<'a> {
    text: &'a str,
    at: usize,
    line: usize,
}

enum Stop {
    Wrong(Wrong),
    /// The line ends before the value does.
    Short,
}

impl From<Wrong> for Stop {
    fn from(wrong: Wrong) -> Stop {
        Stop::Wrong(wrong)
    }
}

impl<'a> Flow<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn blanks(&mut self) {
        self.at = self.text.len() - self.rest().trim_start_matches(' ').len();
    }

    fn take(&mut self, sign: char) -> bool {
        self.blanks();
        let there = self.rest().starts_with(sign);
        self.at += usize::from(there);
        there
    }

    fn bad<T>(&self, why: impl Into<String>) -> Result<T, Stop> {
        Err(Stop::Wrong(Wrong { line: self.line, why: why.into() }))
    }

    /// A value; `within` brackets a comma ends it.
    fn value(&mut self, within: bool, depth: usize) -> Result<Value, Stop> {
        if depth > DEEPEST {
            return self.bad(format!("more than {DEEPEST} brackets in each other"));
        }
        self.blanks();
        match self.rest().chars().next() {
            None => Err(Stop::Short),
            Some('[') => {
                self.at += 1;
                let mut items = Vec::new();
                while !self.take(']') {
                    if !items.is_empty() && !self.take(',') {
                        return if self.rest().is_empty() {
                            Err(Stop::Short)
                        } else {
                            self.bad("expected `,` or `]`")
                        };
                    }
                    // A comma may stand after the last one, too.
                    if items.is_empty() || !self.take(']') {
                        items.push(Node { line: self.line, value: self.value(true, depth + 1)? });
                    } else {
                        break;
                    }
                }
                Ok(Value::List(items))
            }
            Some('{') => {
                self.at += 1;
                let mut members: Vec<Member> = Vec::new();
                while !self.take('}') {
                    if !members.is_empty() && !self.take(',') {
                        return if self.rest().is_empty() {
                            Err(Stop::Short)
                        } else {
                            self.bad("expected `,` or `}`")
                        };
                    }
                    if !members.is_empty() && self.take('}') {
                        break;
                    }
                    let key = match self.value(true, depth + 1)? {
                        Value::Plain(key) | Value::Quoted(key) => key,
                        _ => return self.bad("a key has to be a text"),
                    };
                    if !self.take(':') {
                        return if self.rest().is_empty() {
                            Err(Stop::Short)
                        } else {
                            self.bad("expected `:`")
                        };
                    }
                    if members.iter().any(|member| member.key == key) {
                        return self.bad(format!("the key `{key}` is there twice"));
                    }
                    let value = Node { line: self.line, value: self.value(true, depth + 1)? };
                    members.push(Member { line: self.line, key, value });
                }
                Ok(Value::Map(members))
            }
            Some('\'') => {
                let mut out = String::new();
                self.at += 1;
                loop {
                    let Some(end) = self.rest().find('\'') else {
                        return self.bad("a quotation mark without its end on this line");
                    };
                    out.push_str(&self.rest()[..end]);
                    self.at += end + 1;
                    if !self.rest().starts_with('\'') {
                        return Ok(Value::Quoted(out));
                    }
                    out.push('\'');
                    self.at += 1;
                }
            }
            Some('"') => {
                let (mut out, mut chars) = (String::new(), self.rest()[1..].char_indices());
                while let Some((at, c)) = chars.next() {
                    match c {
                        '"' => {
                            self.at += at + 2;
                            return Ok(Value::Quoted(out));
                        }
                        '\\' => match chars.next() {
                            Some((_, c @ ('"' | '\\' | '/'))) => out.push(c),
                            Some((_, 'n')) => out.push('\n'),
                            Some((_, 't')) => out.push('\t'),
                            Some((_, c)) => return self.bad(format!("`\\{c}` in quotes is not supported")),
                            None => break,
                        },
                        c => out.push(c),
                    }
                }
                self.bad("a quotation mark without its end on this line")
            }
            Some(_) => {
                unusual(self.rest(), self.line)?;
                let rest = self.rest();
                let ends = |(at, c): &(usize, char)| {
                    let after = rest[at + c.len_utf8()..].chars().next();
                    match c {
                        ',' | '[' | ']' | '{' | '}' => within,
                        ':' => after
                            .is_none_or(|c| c == ' ' || (within && matches!(c, ',' | '[' | ']' | '{' | '}'))),
                        _ => false,
                    }
                };
                let end = rest.char_indices().find(ends).map_or(rest.len(), |(at, _)| at);
                if !within && end < rest.len() {
                    return self
                        .bad("`:` within a text: put the text in quotes, or the rest on a line of its own");
                }
                self.at += end;
                let text = rest[..end].trim_end();
                Ok(match text {
                    "~" | "null" | "Null" | "NULL" => Value::Nothing,
                    text => Value::Plain(text.to_string()),
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The value on one line, with the lines of blocks.
    fn shown(node: &Node) -> String {
        match &node.value {
            Value::Nothing => "-".into(),
            Value::Plain(text) => text.clone(),
            Value::Quoted(text) => format!("{text:?}"),
            Value::Block(text) => format!("|{}:{text:?}", node.line),
            Value::Folded => ">".into(),
            Value::List(items) => format!("[{}]", items.iter().map(shown).collect::<Vec<_>>().join(" ")),
            Value::Map(members) => {
                let member = |m: &Member| format!("{}:{}", m.key, shown(&m.value));
                format!("{{{}}}", members.iter().map(member).collect::<Vec<_>>().join(" "))
            }
        }
    }

    #[test]
    fn what_the_files_use() {
        for (expected, text) in [
            ("{a:b}", "a: b"),
            ("{a:b c:-}", "---\n# x\na: b # y\n\nc:\n"),
            ("{a:[x y] b:z}", "a:\n- x\n- y\nb: z"),
            ("{a:[x y] b:z}", "a:\n    - x\n\n    - y # z\nb:   z\r"),
            (
                "{t:[{u:user:anne r:viewer o:doc:1} {u:group:x#member r:a}]}",
                "t:\n  - u: user:anne\n    r: viewer\n    o: doc:1\n  -\n    u: group:x#member\n    r: a",
            ),
            ("[[a b] [c]]", "- - a\n  - b\n- - c"),
            (
                "{m:|3:\"model\\n  schema\\n\\n  # x\" n:1}",
                "# one\nm: |\n  model\n    schema\n\n    # x\nn: 1",
            ),
            ("{m:|2:\"\\nmodel\\n\" n:1}", "m: |-  # the model\n\n  model\n\nn: 1"),
            ("[|2:\"x\"]", "- |\n  x"),
            ("{a:> b:c}", "a: >-\n  x: y\n\n  - z\nb: c"),
            (
                "{a:[x \"y, z\" -] b:{c:true d:[]} \"e\":f}",
                "a: [x, \"y, z\", ~]\nb: {c: true, 'd': []}\n'\"e\"': f",
            ),
            ("{a:[x y] b:{c:d}}", "a: [ # first\n  x, # one\n  y,\n]\nb: {\n  c: d }"),
            (
                "{a:\"it's # \\\" no\" b:\"it's\" c:it's d:a#b}",
                "a: \"it's # \\\" no\"\nb: 'it''s'\nc: it's # so\nd: a#b",
            ),
            ("{a b:c}", "a b: c"),
            ("{k:http://x/?a=b,c}", "k: http://x/?a=b,c"),
            ("-", "# nothing\n"),
            ("{a:-5 b:-x}", "a: -5\nb: -x"),
        ] {
            assert_eq!(parse(text).map(|n| shown(&n)), Ok(expected.to_string()), "{text}");
        }
    }

    #[test]
    fn what_is_not_known_is_refused_with_its_line() {
        for (line, word, text) in [
            (2, "twice", "a: b\na: c"),
            (1, "twice", "a: {b: c, b: d}"),
            (2, "a tab", "a:\n\tb: c"),
            (1, "`&`", "a: &x b"),
            (1, "`*`", "a: *x"),
            (1, "`*`", "a: [*x]"),
            (1, "`!`", "a: !!str b"),
            (1, "`<<`", "<<: b"),
            (1, "only `|`", "a: >2\n   b"),
            (1, "only `|`", "a: |2\n   b"),
            (1, "within a text", "a: b: c"),
            (2, "belongs to nothing", "a: b\n  c"),
            (3, "belongs to nothing", "a:\n    b: c\n  d: e"),
            (3, "belongs to nothing", "- a\n- b\n  - c"),
            (2, "expected a key", "a: b\nc"),
            (2, "belongs to nothing", "a: b\n- c"),
            (1, "after the end", "a: \"b\" c"),
            (1, "after the end", "a: [b] c"),
            (1, "without its end", "a: [b"),
            (1, "without its end", "a: \"b"),
            (1, "`\\x`", "a: \"\\x41\""),
            (3, "more than one", "a: b\n\n---\nc: d"),
            (1, "`%`", "%YAML 1.2"),
            (1, "expected `,`", "a: [\"b\" c]"),
            (1, "`? a` is not", "? a"),
        ] {
            let found = parse(text).expect_err(text);
            assert!(found.line == line && found.why.contains(word), "{text}: {found:?}");
        }
        assert!(parse(&"- ".repeat(10_000)).is_err());
        assert!(parse(&format!("a: {}", "[".repeat(10_000))).is_err());
    }
}
