//! Tokens shared by both concrete syntaxes.

use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tok {
    Ident(String),
    Int(i64),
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
    /// `<` or `⟨`
    LAngle,
    /// `>` or `⟩`
    RAngle,
    /// `->`
    Arrow,
    /// `@gpu`
    AtGpu,
    /// `∃` or `exists`
    Exists,
    /// `ν` or `new`
    New,
    Eof,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) => write!(f, "`{s}`"),
            Tok::Int(n) => write!(f, "`{n}`"),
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
            Tok::Plus => f.write_str("`+`"),
            Tok::Minus => f.write_str("`-`"),
            Tok::Times => f.write_str("`*`"),
            Tok::LAngle => f.write_str("`<`"),
            Tok::RAngle => f.write_str("`>`"),
            Tok::Arrow => f.write_str("`->`"),
            Tok::AtGpu => f.write_str("`@gpu`"),
            Tok::Exists => f.write_str("`exists`"),
            Tok::New => f.write_str("`new`"),
            Tok::Eof => f.write_str("end of input"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Token {
    pub tok: Tok,
    pub pos: Pos,
}

/// A diagnostic of the front-end: a syntax error or a well-formedness error (§1.6).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diag {
    pub pos: Option<Pos>,
    pub msg: String,
}

impl Diag {
    pub fn at(pos: Pos, msg: impl Into<String>) -> Diag {
        Diag { pos: Some(pos), msg: msg.into() }
    }
    pub fn new(msg: impl Into<String>) -> Diag {
        Diag { pos: None, msg: msg.into() }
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

fn is_ident_start(c: char) -> bool {
    // `ν` is the binder keyword of the formal syntax and never part of an identifier,
    // so that `(νc:int, 1)` reads as written in the specification.
    (c.is_alphabetic() && c != 'ν') || c == '_'
}

fn is_ident_continue(c: char) -> bool {
    (c.is_alphanumeric() && c != 'ν') || c == '_' || c == '\''
}

/// Splits source text into tokens. `%` starts a comment that runs to the end of the line.
pub fn lex(src: &str) -> Result<Vec<Token>, Diag> {
    let chars: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let (mut i, mut line, mut col) = (0usize, 1u32, 1u32);
    while i < chars.len() {
        let c = chars[i];
        let pos = Pos { line, col };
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
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if is_ident_start(c) {
            let start = i;
            while i < chars.len() && is_ident_continue(chars[i]) {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            col += (i - start) as u32;
            let tok = match s.as_str() {
                "new" => Tok::New,
                "exists" => Tok::Exists,
                _ => Tok::Ident(s),
            };
            out.push(Token { tok, pos });
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            col += (i - start) as u32;
            let n = s
                .parse::<i64>()
                .map_err(|_| Diag::at(pos, format!("integer literal {s} is out of range")))?;
            out.push(Token { tok: Tok::Int(n), pos });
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
            out.push(Token { tok: Tok::Str(s), pos });
            continue;
        }
        let next = chars.get(i + 1).copied();
        let (tok, len) = match (c, next) {
            (':', Some('=')) => (Tok::ColonEq, 2),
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
            ('<', _) | ('⟨', _) => (Tok::LAngle, 1),
            ('>', _) | ('⟩', _) => (Tok::RAngle, 1),
            ('∃', _) => (Tok::Exists, 1),
            ('ν', _) => (Tok::New, 1),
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
        out.push(Token { tok, pos });
    }
    out.push(Token { tok: Tok::Eof, pos: Pos { line, col } });
    Ok(out)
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
        assert_eq!(a, b);
    }

    #[test]
    fn clause_arrow_needs_adjacent_characters() {
        let toks: Vec<Tok> = lex("p : -int :- 0").unwrap().into_iter().map(|t| t.tok).collect();
        assert_eq!(toks[1], Tok::Colon);
        assert_eq!(toks[2], Tok::Minus);
        assert_eq!(toks[4], Tok::ColonDash);
    }
}
