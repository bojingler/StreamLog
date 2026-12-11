//! JSON for the protocol of `streamlog mcp` (RFC 8259), without a dependency: a value, a
//! reader and a writer. Objects keep the order of their members, numbers keep their text
//! (so an integer of any size reads back as written), and the writer puts a message on one
//! line, as the stdio transport of MCP requires.

use std::fmt::Write as _;

/// A JSON value.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// A number, as written.
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    /// Members in order; a key that occurs twice keeps its first value for [`Json::get`].
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn int(n: impl Into<i128>) -> Json {
        Json::Num(n.into().to_string())
    }

    /// An object from its members.
    pub fn obj<const N: usize>(members: [(&str, Json); N]) -> Json {
        Json::Obj(members.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }

    /// The member `key` of an object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(members) => members.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// A number that is a non-negative integer that fits in 64 bits.
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Json::Num(n) => n.parse().ok(),
            _ => None,
        }
    }

    /// Sets the member `key` of an object, in place if it is there, at the end otherwise.
    pub fn set(&mut self, key: &str, value: Json) {
        if let Json::Obj(members) = self {
            match members.iter_mut().find(|(k, _)| k == key) {
                Some((_, v)) => *v = value,
                None => members.push((key.to_string(), value)),
            }
        }
    }

    /// The value on one line, without spaces.
    pub fn to_line(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => out.push_str(n),
            Json::Str(s) => quote(s, out),
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write(out);
                }
                out.push(']');
            }
            Json::Obj(members) => {
                out.push('{');
                for (i, (k, v)) in members.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    quote(k, out);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }

    /// Reads one JSON value from `text`, with nothing but white space after it.
    pub fn parse(text: &str) -> Result<Json, String> {
        let mut r = Reader { chars: text.chars().collect(), at: 0, depth: 0 };
        let value = r.value()?;
        r.space();
        if r.at < r.chars.len() {
            return Err(format!("unexpected `{}` after the value at character {}", r.chars[r.at], r.at));
        }
        Ok(value)
    }
}

/// A string with the escapes JSON needs; every control character escaped, so that the text
/// never holds a line break.
fn quote(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\u{2028}' || c == '\u{2029}' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The deepest nesting the reader accepts: a message deeper than this is refused rather
/// than allowed to exhaust the stack.
const MAX_DEPTH: usize = 256;

struct Reader {
    chars: Vec<char>,
    at: usize,
    depth: usize,
}

impl Reader {
    fn space(&mut self) {
        while self.chars.get(self.at).is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
            self.at += 1;
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }

    fn expect(&mut self, c: char) -> Result<(), String> {
        if self.peek() == Some(c) {
            self.at += 1;
            Ok(())
        } else {
            Err(format!("expected `{c}` at character {}", self.at))
        }
    }

    fn word(&mut self, w: &str, value: Json) -> Result<Json, String> {
        for c in w.chars() {
            self.expect(c)?;
        }
        Ok(value)
    }

    fn value(&mut self) -> Result<Json, String> {
        self.space();
        match self.peek() {
            None => Err("unexpected end of the text".into()),
            Some('n') => self.word("null", Json::Null),
            Some('t') => self.word("true", Json::Bool(true)),
            Some('f') => self.word("false", Json::Bool(false)),
            Some('"') => self.string().map(Json::Str),
            Some('[') => {
                self.nest()?;
                self.at += 1;
                let mut items = Vec::new();
                self.space();
                if self.peek() == Some(']') {
                    self.at += 1;
                } else {
                    loop {
                        items.push(self.value()?);
                        self.space();
                        match self.peek() {
                            Some(',') => self.at += 1,
                            Some(']') => {
                                self.at += 1;
                                break;
                            }
                            _ => return Err(format!("expected `,` or `]` at character {}", self.at)),
                        }
                    }
                }
                self.depth -= 1;
                Ok(Json::Arr(items))
            }
            Some('{') => {
                self.nest()?;
                self.at += 1;
                let mut members = Vec::new();
                self.space();
                if self.peek() == Some('}') {
                    self.at += 1;
                } else {
                    loop {
                        self.space();
                        let key = self.string()?;
                        self.space();
                        self.expect(':')?;
                        members.push((key, self.value()?));
                        self.space();
                        match self.peek() {
                            Some(',') => self.at += 1,
                            Some('}') => {
                                self.at += 1;
                                break;
                            }
                            _ => return Err(format!("expected `,` or `}}` at character {}", self.at)),
                        }
                    }
                }
                self.depth -= 1;
                Ok(Json::Obj(members))
            }
            Some(c) if c == '-' || c.is_ascii_digit() => self.number(),
            Some(c) => Err(format!("unexpected `{c}` at character {}", self.at)),
        }
    }

    fn nest(&mut self) -> Result<(), String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("the value nests more than {MAX_DEPTH} levels"));
        }
        Ok(())
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.at;
        if self.peek() == Some('-') {
            self.at += 1;
        }
        let digits = |r: &mut Reader| {
            let from = r.at;
            while r.peek().is_some_and(|c| c.is_ascii_digit()) {
                r.at += 1;
            }
            r.at > from
        };
        if !digits(self) {
            return Err(format!("a number without digits at character {start}"));
        }
        if self.peek() == Some('.') {
            self.at += 1;
            if !digits(self) {
                return Err(format!("a fraction without digits at character {}", self.at));
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            self.at += 1;
            if matches!(self.peek(), Some('+' | '-')) {
                self.at += 1;
            }
            if !digits(self) {
                return Err(format!("an exponent without digits at character {}", self.at));
            }
        }
        Ok(Json::Num(self.chars[start..self.at].iter().collect()))
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect('"')?;
        let mut out = String::new();
        loop {
            let Some(c) = self.peek() else { return Err("a string without its end".into()) };
            self.at += 1;
            match c {
                '"' => return Ok(out),
                '\\' => {
                    let Some(e) = self.peek() else { return Err("a string without its end".into()) };
                    self.at += 1;
                    match e {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let unit = self.hex4()?;
                            // A surrogate pair stands for one character.
                            if (0xD800..0xDC00).contains(&unit) {
                                self.expect('\\')?;
                                self.expect('u')?;
                                let low = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&low) {
                                    return Err("a high surrogate without its low one".into());
                                }
                                let c = 0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00);
                                out.push(char::from_u32(c).ok_or("an invalid surrogate pair")?);
                            } else {
                                out.push(char::from_u32(unit).ok_or("a lone low surrogate")?);
                            }
                        }
                        other => return Err(format!("an unknown escape `\\{other}`")),
                    }
                }
                c if (c as u32) < 0x20 => return Err("a control character in a string".into()),
                c => out.push(c),
            }
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let mut n = 0;
        for _ in 0..4 {
            let c = self.peek().ok_or("a `\\u` escape without four digits")?;
            n = n * 16 + c.to_digit(16).ok_or("a `\\u` escape without four hex digits")?;
            self.at += 1;
        }
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_read_back_as_written() {
        let text = r#"{"jsonrpc":"2.0","id":7,"params":{"a":[1,-2.5e3,true,false,null],"s":"x\ny\"z\\é😀"}}"#;
        let v = Json::parse(text).unwrap();
        assert_eq!(v.to_line(), text);
        assert_eq!(v.get("id").and_then(Json::as_u64), Some(7));
        let s = v.get("params").and_then(|p| p.get("s")).and_then(Json::as_str).unwrap();
        assert_eq!(s, "x\ny\"z\\é😀");
        // Escapes in, the same characters out; a line break never goes out raw.
        assert_eq!(Json::parse(r#""\ud83d\ude00\u00e9\t""#).unwrap(), Json::str("😀é\t"));
        assert!(!Json::str("a\nb\u{2028}").to_line().contains('\n'));
        // Big integers keep their text.
        assert_eq!(
            Json::parse("123456789012345678901234567890").unwrap().to_line(),
            "123456789012345678901234567890"
        );
    }

    #[test]
    fn malformed_text_is_refused() {
        for bad in ["", "{", "[1,]", "{\"a\" 1}", "01x", "\"\\q\"", "\"a", "nul", "[1] 2", "\"\\ud800\"", "-"]
        {
            assert!(Json::parse(bad).is_err(), "{bad}");
        }
        let deep = "[".repeat(1000) + &"]".repeat(1000);
        assert!(Json::parse(&deep).is_err());
    }
}
