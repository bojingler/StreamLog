//! Tokens shared by both concrete syntaxes.

use std::fmt;
use streamlog_core::{Integer, Pole};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
    /// The file of a program read from several (docs/language/syntax.md, *Included files*): an index
    /// into the names the loader returns, 0 for the root file. Displaying a position shows
    /// the line and column only; the caller names the file.
    pub file: u32,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tok {
    /// An identifier, or a qualified name `ns::name` of a built-in (§1.1).
    Ident(String),
    /// A decimal numeral, of any size (§1.2).
    Int(Integer),
    /// A rational literal `n/d`, one token: a numeral, a slash and a numeral that is not
    /// zero, with no space in between (§1.2).
    Rat(Integer, Integer),
    /// A type parameter written `'a` (unrestricted) or `''a` / `⋄a` (name-free, §1.9). A
    /// Greek identifier in a type is a parameter as well; the parser decides that.
    TyParam(String, bool),
    Str(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Dot,
    Colon,
    /// `:=`
    ColonEq,
    /// `:-`
    ColonDash,
    Eq,
    Bar,
    Bang,
    Question,
    Semi,
    Plus,
    /// `-` or `−`
    Minus,
    /// `*` or `×`
    Times,
    /// `⟨`, which opens a send
    LAngle,
    /// `⟩`
    RAngle,
    /// `<`: a comparison, or in the formal syntax the ASCII spelling of `⟨` where an action
    /// stands (the parser decides by position)
    Lt,
    /// `>`: a comparison, or the ASCII spelling of `⟩`
    Gt,
    /// `=<` or `≤`
    Le,
    /// `>=` or `≥`
    Ge,
    /// `==`
    EqEq,
    /// `\==` or `≠`
    NotEq,
    /// `/` outside a rational literal: division on `rat`
    Slash,
    LBracket,
    RBracket,
    /// `->`
    Arrow,
    /// `@gpu`
    AtGpu,
    /// `∃` or `exists`
    Exists,
    /// `ν` or `new`
    New,
    /// `¬`, a negated call (§1.4); its ASCII spelling `not` is an identifier that the parser
    /// reads as negation where a goal begins with it and a call follows
    Not,
    /// `⁺` or `⁻` after a channel name, ASCII `^+` and `^-`: an end of the channel (§1.3,
    /// v0.13)
    Up(Pole),
    /// Where the text could not be read (`lex_all`): what follows on the line is left out.
    Bad,
    Eof,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) => write!(f, "`{s}`"),
            Tok::Int(n) => write!(f, "`{n}`"),
            Tok::Rat(n, d) => write!(f, "`{n}/{d}`"),
            Tok::TyParam(a, nf) => {
                write!(f, "`{}`", streamlog_core::param_to_string(&streamlog_core::Symbol::new(a), *nf))
            }
            Tok::Str(s) => write!(f, "{s:?}"),
            Tok::LParen => f.write_str("`(`"),
            Tok::RParen => f.write_str("`)`"),
            Tok::LBrace => f.write_str("`{`"),
            Tok::RBrace => f.write_str("`}`"),
            Tok::Comma => f.write_str("`,`"),
            Tok::Dot => f.write_str("`.`"),
            Tok::Colon => f.write_str("`:`"),
            Tok::ColonEq => f.write_str("`:=`"),
            Tok::ColonDash => f.write_str("`:-`"),
            Tok::Eq => f.write_str("`=`"),
            Tok::Bar => f.write_str("`|`"),
            Tok::Bang => f.write_str("`!`"),
            Tok::Question => f.write_str("`?`"),
            Tok::Semi => f.write_str("`;`"),
            Tok::Up(p) => write!(f, "`{}`", p.mark()),
            Tok::Plus => f.write_str("`+`"),
            Tok::Minus => f.write_str("`-`"),
            Tok::Times => f.write_str("`*`"),
            Tok::LAngle => f.write_str("`⟨`"),
            Tok::RAngle => f.write_str("`⟩`"),
            Tok::Lt => f.write_str("`<`"),
            Tok::Gt => f.write_str("`>`"),
            Tok::Le => f.write_str("`=<`"),
            Tok::Ge => f.write_str("`>=`"),
            Tok::EqEq => f.write_str("`==`"),
            Tok::NotEq => f.write_str("`\\==`"),
            Tok::Slash => f.write_str("`/`"),
            Tok::LBracket => f.write_str("`[`"),
            Tok::RBracket => f.write_str("`]`"),
            Tok::Arrow => f.write_str("`->`"),
            Tok::AtGpu => f.write_str("`@gpu`"),
            Tok::Exists => f.write_str("`exists`"),
            Tok::New => f.write_str("`new`"),
            Tok::Not => f.write_str("`¬`"),
            Tok::Bad => f.write_str("text that cannot be read"),
            Tok::Eof => f.write_str("end of input"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Token {
    pub tok: Tok,
    pub pos: Pos,
    /// Where the token ends: the position just after its last character.
    pub end: Pos,
}

/// A diagnostic of the front-end: a syntax error or a well-formedness error (§1.6).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diag {
    pub pos: Option<Pos>,
    pub msg: String,
    /// The file it is about, if that is not the root file of the program: a file that the
    /// root includes (docs/language/syntax.md, *Included files*).
    pub file: Option<String>,
}

impl Diag {
    /// The same about `part`, which is a slice of the one line `line`, with its position in
    /// that line.
    pub fn within(mut self, line: &str, part: &str) -> Diag {
        let start = (part.as_ptr() as usize).saturating_sub(line.as_ptr() as usize);
        if let (Some(pos), Some(before)) = (&mut self.pos, line.get(..start)) {
            pos.col += before.chars().count() as u32;
        }
        self
    }

    pub fn at(pos: Pos, msg: impl Into<String>) -> Diag {
        Diag { pos: Some(pos), msg: msg.into(), file: None }
    }
    pub fn new(msg: impl Into<String>) -> Diag {
        Diag { pos: None, msg: msg.into(), file: None }
    }

    /// The diagnostic with the name of its file in front, `root` if it is about the root
    /// file: `prog.kl1:3:5: …`, or `lib/geo.kl1:7:1: …` for an included file.
    pub fn located(&self, root: &str) -> String {
        let file = self.file.as_deref().unwrap_or(root);
        match self.pos {
            Some(_) => format!("{file}:{self}"),
            None => format!("{file}: {self}"),
        }
    }
}

impl fmt::Display for Diag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.pos {
            Some(p) => write!(f, "{p}: {}", self.msg),
            None => f.write_str(&self.msg),
        }
    }
}

impl std::error::Error for Diag {}

/// A mailbox capacity `κ ∈ ℕ₊` (§1.1) that fits the runtime's counters, if the numeral is
/// one.
pub fn capacity(n: &Integer) -> Option<u32> {
    n.small().and_then(|n| u32::try_from(n).ok()).filter(|n| *n >= 1)
}

pub(crate) fn is_ident_start(c: char) -> bool {
    // `ν` is the binder keyword of the formal syntax and never part of an identifier,
    // so that `(νc:int, 1)` reads as written in the specification.
    (c.is_alphabetic() && c != 'ν') || c == '_'
}

pub(crate) fn is_ident_continue(c: char) -> bool {
    (c.is_alphanumeric() && c != 'ν') || c == '_' || c == '\''
}

/// A number, a full stop and a digit without a space is no text of the language: `1.0` would be `1`
/// and then the end of the process, and a decimal literal could never come after that (§1.1, *What a
/// later version may take*; §6, item 14). `i` is the place after the number. A name that ends in a
/// digit is not a number: `x1.0` stays `x1 . 0`.
fn no_decimal(chars: &[char], i: usize, number: &str, pos: Pos) -> Result<(), Diag> {
    if chars.get(i) != Some(&'.') || !chars.get(i + 1).is_some_and(|c| c.is_ascii_digit()) {
        return Ok(());
    }
    let digits: String = chars[i + 1..].iter().take_while(|c| c.is_ascii_digit()).collect();
    let end = if digits == "0" {
        format!("; to end the process after `{number}`, write `{number} . 0`")
    } else {
        String::new()
    };
    Err(Diag::at(
        pos,
        format!(
            "`{number}.{digits}` is not a number here: a rational is written as a fraction, such as `3/2`{end}"
        ),
    ))
}

/// A number directly followed by a letter or `_` is no text of the language, so that a later
/// numeral with an exponent, a base, a unit or separated digits changes no program (§1.1, since
/// v0.13.9; `_`, which starts a name as a letter does, is ours). `i` is the place after the number.
fn no_suffix(chars: &[char], i: usize, number: &str, pos: Pos) -> Result<(), Diag> {
    if !chars.get(i).is_some_and(|c| c.is_alphabetic() || *c == '_') {
        return Ok(());
    }
    let word: String = chars[i..].iter().take_while(|c| c.is_alphanumeric() || **c == '_').collect();
    Err(Diag::at(
        pos,
        format!(
            "`{number}{word}` is neither a number nor a name: put a space between the two, `{number} {word}` (§1.1)"
        ),
    ))
}

/// A numeral has no leading zero, except `0` itself (§1.2): `007` and `1/02` are no text of the language, so
/// that `main = 00` is no second way to write the end of a process and a later version may give such
/// digits a meaning. `shown` is the number without them.
fn no_leading_zero(numerals: &[&str], shown: &dyn Fn() -> String, pos: Pos) -> Result<(), Diag> {
    if !numerals.iter().any(|n| n.len() > 1 && n.starts_with('0')) {
        return Ok(());
    }
    let written = numerals.join("/");
    Err(Diag::at(pos, format!("`{written}` has a leading zero: a numeral is written without, `{}`", shown())))
}

/// Splits source text into tokens. `%` starts a comment that runs to the end of the line.
pub fn lex(src: &str) -> Result<Vec<Token>, Diag> {
    lex_file(src, 0)
}

/// Splits the text of the file with the given index into tokens (see [`Pos::file`]).
pub fn lex_file(src: &str, file: u32) -> Result<Vec<Token>, Diag> {
    lex_collecting(src, file, None)
}

/// The comments of a text, each with its line and its text after the `%`, and the line of
/// the first token, if there is one (`streamlog fmt` keeps the comments, C27). A text that
/// does not lex has none.
pub fn comments(src: &str) -> (Vec<(u32, String)>, Option<u32>) {
    let mut found = Vec::new();
    match lex_collecting(src, 0, Some(&mut found)) {
        Ok(tokens) => (found, tokens.first().map(|t| t.pos.line)),
        Err(_) => (Vec::new(), None),
    }
}

fn lex_collecting(
    src: &str,
    file: u32,
    comments: Option<&mut Vec<(u32, String)>>,
) -> Result<Vec<Token>, Diag> {
    let chars: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    lex_from(&chars, 0, 1, file, comments, &mut out)?;
    Ok(out)
}

/// The tokens of a text with every error in it, one a line: an error leaves the token [`Tok::Bad`]
/// in its place, and the reading goes on with the next line; of the rest of the line the words stay,
/// each as an identifier, for whoever asks what could be meant there, and a full stop at its end. No
/// token goes over a line end.
pub(crate) fn lex_all(src: &str, file: u32) -> (Vec<Token>, Vec<Diag>) {
    let chars: Vec<char> = src.chars().collect();
    let (mut out, mut diags) = (Vec::new(), Vec::new());
    let (mut start, mut line) = (0, 1);
    while let Err(d) = lex_from(&chars, start, line, file, None, &mut out) {
        let pos = d.pos.unwrap_or(Pos { line, col: 1, file });
        out.push(Token { tok: Tok::Bad, pos, end: pos });
        diags.push(d);
        let next = |i: usize| chars[i..].iter().position(|c| *c == '\n').map_or(chars.len(), |n| i + n + 1);
        while line < pos.line {
            (start, line) = (next(start), line + 1);
        }
        let line_end = next(start);
        let mut i = (start + pos.col as usize - 1).min(line_end);
        let rest = (i..line_end).find(|i| chars[*i] == '%').unwrap_or(line_end);
        while i < rest {
            let from = i;
            while i < rest && (is_ident_continue(chars[i]) || i > from && chars[i] == ':') {
                i += 1;
            }
            if i > from {
                let word: String = chars[from..i].iter().collect();
                let at = |i: usize| Pos { col: (i - start) as u32 + 1, ..pos };
                let tok = Tok::Ident(word.trim_matches(':').to_string());
                out.push(Token { tok, pos: at(from), end: at(i) });
            }
            i = i.max(from + 1);
        }
        if let Some(last) = (start..rest).rev().find(|i| !chars[*i].is_whitespace()) {
            if chars[last] == '.' {
                let at = |i: usize| Pos { col: (i - start) as u32 + 1, ..pos };
                out.push(Token { tok: Tok::Dot, pos: at(last), end: at(last + 1) });
            }
        }
        (start, line) = (line_end, line + 1);
    }
    (out, diags)
}

/// Appends the tokens of the text from character `i` on, which begins line `line`.
fn lex_from(
    chars: &[char],
    mut i: usize,
    mut line: u32,
    file: u32,
    mut comments: Option<&mut Vec<(u32, String)>>,
    out: &mut Vec<Token>,
) -> Result<(), Diag> {
    let mut col = 1u32;
    while i < chars.len() {
        let c = chars[i];
        let pos = Pos { line, col, file };
        let advance = |n: usize, i: &mut usize, col: &mut u32| {
            *i += n;
            *col += n as u32;
        };
        if c == '\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if c.is_whitespace() {
            advance(1, &mut i, &mut col);
            continue;
        }
        if c == '%' {
            let start = i + 1;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if let Some(found) = comments.as_deref_mut() {
                let text: String = chars[start..i].iter().collect();
                found.push((line, text.trim_end_matches('\r').to_string()));
            }
            continue;
        }
        if is_ident_start(c) {
            let start = i;
            while i < chars.len() && is_ident_continue(chars[i]) {
                i += 1;
            }
            // A qualified name `ns::name` is one token: a namespace and a name (§1.1).
            let qualified = |i: usize| {
                i + 2 < chars.len() && chars[i] == ':' && chars[i + 1] == ':' && is_ident_start(chars[i + 2])
            };
            if qualified(i) {
                i += 2;
                while i < chars.len() && is_ident_continue(chars[i]) {
                    i += 1;
                }
                if qualified(i) {
                    return Err(Diag::at(
                        pos,
                        "a qualified name is a namespace and a name, `ns::name`, with one `::` (§1.1)",
                    ));
                }
            }
            let s: String = chars[start..i].iter().collect();
            col += (i - start) as u32;
            let tok = match s.as_str() {
                "new" => Tok::New,
                "exists" => Tok::Exists,
                _ => Tok::Ident(s),
            };
            out.push(Token { tok, pos, end: Pos { line, col, file } });
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            col += (i - start) as u32;
            // Integers have no size limit (§1.2), so every numeral is a literal.
            let n =
                Integer::parse(&s).ok_or_else(|| Diag::at(pos, format!("`{s}` is not a decimal numeral")))?;
            // A rational literal `n/d` is one token (§1.2).
            if chars.get(i) == Some(&'/') && chars.get(i + 1).is_some_and(|c| c.is_ascii_digit()) {
                let dstart = i + 1;
                let mut j = dstart;
                while j < chars.len() && chars[j].is_ascii_digit() {
                    j += 1;
                }
                let ds: String = chars[dstart..j].iter().collect();
                col += (j - i) as u32;
                i = j;
                let d = Integer::parse(&ds)
                    .ok_or_else(|| Diag::at(pos, format!("`{ds}` is not a decimal numeral")))?;
                if d.small() == Some(0) {
                    return Err(Diag::at(
                        pos,
                        format!(
                            "`{s}/{ds}` is not a literal: the denominator of a rational literal is a numeral that is not zero (§1.2); a division `{s} / {ds}`, with spaces, divides at run time and has no answer"
                        ),
                    ));
                }
                no_leading_zero(&[&s, &ds], &|| format!("{n}/{d}"), pos)?;
                no_decimal(chars, i, &format!("{s}/{ds}"), pos)?;
                no_suffix(chars, i, &format!("{s}/{ds}"), pos)?;
                out.push(Token { tok: Tok::Rat(n, d), pos, end: Pos { line, col, file } });
                continue;
            }
            no_leading_zero(&[&s], &|| n.to_string(), pos)?;
            no_decimal(chars, i, &s, pos)?;
            no_suffix(chars, i, &s, pos)?;
            out.push(Token { tok: Tok::Int(n), pos, end: Pos { line, col, file } });
            continue;
        }
        // A type parameter: `'a`, `''a` or `⋄a` (§1.9).
        if c == '\'' || c == '⋄' {
            let marks = if c == '⋄' || chars.get(i + 1) == Some(&'\'') { 2 } else { 1 };
            let skip = if c == '⋄' { 1 } else { marks };
            let start = i + skip;
            if !chars.get(start).is_some_and(|ch| is_ident_start(*ch)) {
                return Err(Diag::at(
                    pos,
                    "a type parameter is written `'a`, `''a`, `α` or `⋄α`: a mark followed by a name (§1.9)",
                ));
            }
            let mut j = start;
            while j < chars.len() && is_ident_continue(chars[j]) && chars[j] != '\'' {
                j += 1;
            }
            let name: String = chars[start..j].iter().collect();
            col += (j - i) as u32;
            i = j;
            out.push(Token { tok: Tok::TyParam(name, marks == 2), pos, end: Pos { line, col, file } });
            continue;
        }
        if c == '"' {
            let mut s = String::new();
            let mut j = i + 1;
            loop {
                match chars.get(j) {
                    None | Some('\n') => return Err(Diag::at(pos, "unterminated string literal")),
                    Some('"') => break,
                    Some('\\') => {
                        match chars.get(j + 1) {
                            Some('n') => s.push('\n'),
                            Some('t') => s.push('\t'),
                            Some('r') => s.push('\r'),
                            Some('0') => s.push('\0'),
                            Some('u') => {
                                // `\u{…}`: one to six hexadecimal digits, a scalar value.
                                let digits: String = chars
                                    .iter()
                                    .skip(j + 3)
                                    .take_while(|c| c.is_ascii_hexdigit())
                                    .take(7)
                                    .collect();
                                let end = j + 3 + digits.len();
                                let value = u32::from_str_radix(&digits, 16).ok().and_then(char::from_u32);
                                match value {
                                    Some(c)
                                        if digits.len() <= 6
                                            && chars.get(j + 2) == Some(&'{')
                                            && chars.get(end) == Some(&'}') =>
                                    {
                                        s.push(c);
                                    }
                                    _ => {
                                        return Err(Diag::at(
                                            pos,
                                            "`\\u` in a string literal is `\\u{…}` with the number of a character in \
                                             one to six hexadecimal digits",
                                        ));
                                    }
                                }
                                j = end + 1;
                                continue;
                            }
                            Some('\\') => s.push('\\'),
                            Some('"') => s.push('"'),
                            _ => return Err(Diag::at(pos, "unknown escape in string literal")),
                        }
                        j += 2;
                    }
                    Some(ch) => {
                        s.push(*ch);
                        j += 1;
                    }
                }
            }
            col += (j + 1 - i) as u32;
            i = j + 1;
            out.push(Token { tok: Tok::Str(s), pos, end: Pos { line, col, file } });
            continue;
        }
        let next = chars.get(i + 1).copied();
        let (tok, len) = match (c, next) {
            (':', Some('=')) => (Tok::ColonEq, 2),
            ('=', Some('<')) => (Tok::Le, 2),
            ('=', Some('=')) => (Tok::EqEq, 2),
            ('>', Some('=')) => (Tok::Ge, 2),
            ('\\', Some('=')) if chars.get(i + 2) == Some(&'=') => (Tok::NotEq, 3),
            (':', Some('-')) => (Tok::ColonDash, 2),
            ('-', Some('>')) => (Tok::Arrow, 2),
            ('(', _) => (Tok::LParen, 1),
            (')', _) => (Tok::RParen, 1),
            ('{', _) => (Tok::LBrace, 1),
            ('}', _) => (Tok::RBrace, 1),
            (',', _) => (Tok::Comma, 1),
            ('.', _) => (Tok::Dot, 1),
            (':', _) => (Tok::Colon, 1),
            ('=', _) => (Tok::Eq, 1),
            ('|', _) => (Tok::Bar, 1),
            ('!', _) => (Tok::Bang, 1),
            ('?', _) => (Tok::Question, 1),
            (';', _) => (Tok::Semi, 1),
            ('+', _) => (Tok::Plus, 1),
            ('-', _) | ('−', _) => (Tok::Minus, 1),
            ('*', _) | ('×', _) => (Tok::Times, 1),
            ('⟨', _) => (Tok::LAngle, 1),
            ('⟩', _) => (Tok::RAngle, 1),
            ('<', _) => (Tok::Lt, 1),
            ('>', _) => (Tok::Gt, 1),
            ('≤', _) => (Tok::Le, 1),
            ('≥', _) => (Tok::Ge, 1),
            ('≠', _) => (Tok::NotEq, 1),
            ('/', _) => (Tok::Slash, 1),
            ('[', _) => (Tok::LBracket, 1),
            (']', _) => (Tok::RBracket, 1),
            ('∃', _) => (Tok::Exists, 1),
            ('ν', _) => (Tok::New, 1),
            ('⁺', _) => (Tok::Up(Pole::Send), 1),
            ('⁻', _) => (Tok::Up(Pole::Recv), 1),
            ('^', Some('+')) => (Tok::Up(Pole::Send), 2),
            ('^', Some('-')) => (Tok::Up(Pole::Recv), 2),
            ('¬', _) => (Tok::Not, 1),
            ('@', _) => {
                let word: String = chars[i + 1..].iter().take_while(|ch| is_ident_continue(**ch)).collect();
                if word == "gpu" {
                    (Tok::AtGpu, 4)
                } else {
                    return Err(Diag::at(pos, format!("unknown annotation `@{word}`")));
                }
            }
            _ => return Err(Diag::at(pos, format!("unexpected character `{c}`"))),
        };
        advance(len, &mut i, &mut col);
        out.push(Token { tok, pos, end: Pos { line, col, file } });
    }
    out.push(Token { tok: Tok::Eof, pos: Pos { line, col, file }, end: Pos { line, col, file } });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nu_is_a_keyword_not_a_letter() {
        let toks: Vec<Tok> = lex("(νc:int, 1)").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[1], Tok::New);
        assert_eq!(toks[2], Tok::Ident("c".into()));
    }

    #[test]
    fn unicode_and_ascii_spellings_agree() {
        let a: Vec<Tok> = lex("(∃x:int) c⟨x⟩ . 0").unwrap().into_iter().map(|t| t.tok).collect();
        let b: Vec<Tok> = lex("(exists x:int) c<x> . 0").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(a[..7], b[..7]);
        // `<` and `>` are tokens of their own: the parser reads them as a send where an
        // action stands, and as comparisons where a query stands.
        assert_eq!((&a[7], &b[7]), (&Tok::LAngle, &Tok::Lt));
        assert_eq!((&a[9], &b[9]), (&Tok::RAngle, &Tok::Gt));
        let c: Vec<Tok> =
            lex("a =< b ≤ c >= d ≥ e == f \\== g ≠ h").unwrap().into_iter().map(|t| t.tok).collect();
        let ops: Vec<&Tok> = c.iter().skip(1).step_by(2).take(7).collect();
        assert_eq!(ops, [&Tok::Le, &Tok::Le, &Tok::Ge, &Tok::Ge, &Tok::EqEq, &Tok::NotEq, &Tok::NotEq]);
    }

    #[test]
    fn qualified_names_and_large_numerals_are_single_tokens() {
        let toks: Vec<Tok> =
            lex("int::add(18446744073709551616, x, y)").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[0], Tok::Ident("int::add".into()));
        assert_eq!(toks[2], Tok::Int(Integer::parse("18446744073709551616").unwrap()));
        // A qualified name has one namespace (§1.1).
        assert!(lex("a::b::c").unwrap_err().to_string().contains("one `::`"));
        // A type annotation and a clause arrow are not qualified names.
        let toks: Vec<Tok> = lex("(∃x:int) p :- 0").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[3], Tok::Colon);
    }

    #[test]
    fn rational_literals_and_type_parameters_are_single_tokens() {
        let toks: Vec<Tok> = lex("4/2 'a ''b ⋄α α").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[0], Tok::Rat(Integer::from(4), Integer::from(2)));
        assert_eq!(toks[1], Tok::TyParam("a".into(), false));
        assert_eq!(toks[2], Tok::TyParam("b".into(), true));
        assert_eq!(toks[3], Tok::TyParam("α".into(), true));
        assert_eq!(toks[4], Tok::Ident("α".into()));
        assert!(lex("1/0").unwrap_err().msg.contains("not a literal"));
        // With spaces, or after a name, `/` is the division operator.
        let toks: Vec<Tok> = lex("1 / 2 x/2 3/ 4").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[1], Tok::Slash);
        assert_eq!(toks[4], Tok::Slash);
        assert_eq!((&toks[6], &toks[7]), (&Tok::Int(Integer::from(3)), &Tok::Slash));
    }

    #[test]
    fn every_string_is_read_as_it_is_written() {
        let read = |src: &str| match lex(src) {
            Ok(tokens) => match &tokens[0].tok {
                Tok::Str(s) => Ok(s.to_string()),
                other => panic!("{src}: {other:?}"),
            },
            Err(d) => Err(d.msg),
        };
        // Every character, alone: those written as an escape, and those that stand for themselves.
        for c in (0..=0x10FFFF).filter_map(char::from_u32) {
            let s = c.to_string();
            let written = streamlog_core::quoted(&s);
            assert!(!written.contains(['\n', '\r', '\u{2028}', '\u{2029}']), "{written:?}");
            assert_eq!(read(&written).as_deref(), Ok(s.as_str()), "{written}");
        }
        assert_eq!(read("\"\\0\\u{41}\\u{1F600}\\u{00000a}\""), Ok("\0A\u{1F600}\n".to_string()));
        for bad in ["\\u41", "\\u{}", "\\u{D800}", "\\u{110000}", "\\u{0000041}", "\\u{41", "\\u{4g}", "\\u"]
        {
            assert!(read(&format!("\"{bad}\"")).unwrap_err().contains("in a string literal is"), "{bad}");
        }
        assert!(read("\"\\x41\"").unwrap_err().contains("unknown escape"));
    }

    #[test]
    fn clause_arrow_needs_adjacent_characters() {
        let toks: Vec<Tok> = lex("p : -int :- 0").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[1], Tok::Colon);
        assert_eq!(toks[2], Tok::Minus);
        assert_eq!(toks[4], Tok::ColonDash);
    }
}
