//! JSON for the protocol of `streamlog mcp` (RFC 8259), without a dependency: a value, a
//! reader and a writer. Objects keep the order of their members, numbers keep their text
//! (so an integer of any size reads back as written), and the writer puts a message on one
//! line, as the stdio transport of MCP requires.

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

    /// Reads one JSON value from `text`, with nothing but white space after it, by the
    /// reader of `streamlog_syntax::data` (the one that reads table files).
    pub fn parse(text: &str) -> Result<Json, String> {
        match streamlog_syntax::data::parse_json_within(text, 0, MAX_DEPTH) {
            Ok((value, _)) => Ok(Json::from(value)),
            Err(d) => Err(match d.pos {
                Some(p) => format!("line {}, column {}: {}", p.line, p.col, d.msg),
                None => d.msg,
            }),
        }
    }
}

impl From<streamlog_syntax::data::Json> for Json {
    fn from(value: streamlog_syntax::data::Json) -> Json {
        use streamlog_syntax::data::Json as J;
        match value {
            J::Null => Json::Null,
            J::Bool(b) => Json::Bool(b),
            J::Num(n) => Json::Num(n),
            J::Str(s) => Json::Str(s),
            J::Arr(items) => Json::Arr(items.into_iter().map(|(v, _)| Json::from(v)).collect()),
            J::Obj(members) => Json::Obj(members.into_iter().map(|(k, v, _)| (k, Json::from(v))).collect()),
        }
    }
}

/// A string with the escapes JSON needs, on one line (`streamlog_syntax::data::json_quote`).
fn quote(s: &str, out: &mut String) {
    streamlog_syntax::data::json_quote(s, out);
}

/// The deepest nesting a message may have: a message deeper than this is refused rather
/// than allowed to exhaust the stack.
const MAX_DEPTH: usize = 256;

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
