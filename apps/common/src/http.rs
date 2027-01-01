//! As much of HTTP/1.1 as the gate needs: one request on a connection, with a body of a length that is told beforehand. There is no TLS: the gate listens on the machine itself, and
//! a plug-in lives on the container's own network or behind a program that adds it.

use crate::json::Json;
use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

const MAX_HEAD: usize = 32 << 10;
/// The content of a file that is to be written comes in the request.
const MAX_BODY: usize = 32 << 20;
/// From so many on the oldest that says nothing is ended, and nobody gets in beyond the second number. A program may have 256 files open on a Mac, and each connection is one.
/// Windows has no such limit, and takes longer to begin a thread and to end one ([`Incoming::read`]).
const MAX_CONNECTIONS: usize = if cfg!(windows) { 400 } else { 100 };
const MOST_CONNECTIONS: usize = if cfg!(windows) { 1000 } else { 160 };
/// A request has to be there within this time, as a whole.
const PATIENCE: Duration = Duration::from_secs(10);

pub struct Request {
    pub method: String,
    pub path: String,
    headers: Vec<(String, String)>,
    pub body: String,
}

impl Request {
    /// This header, named in lower case; `None` also if it is there twice.
    pub fn header(&self, name: &str) -> Option<&str> {
        header(&self.headers, name).ok().flatten()
    }
}

pub struct Response {
    pub status: u16,
    pub body: Json,
}

impl Response {
    pub fn ok(body: Json) -> Response {
        Response { status: 200, body }
    }

    pub fn error(status: u16, why: impl Into<String>) -> Response {
        Response { status, body: Json::object([("error", Json::text(why))]) }
    }
}

fn header<'a>(headers: &'a [(String, String)], name: &str) -> Result<Option<&'a str>, ()> {
    let mut all = headers.iter().filter(|(n, _)| n == name);
    match (all.next(), all.next()) {
        (Some(_), Some(_)) => Err(()),
        (first, _) => Ok(first.map(|(_, value)| value.as_str())),
    }
}

/// Reads until `enough` says how long it is to be, or the other side ends.
struct Incoming<'a> {
    stream: &'a TcpStream,
    until: Instant,
    bytes: Vec<u8>,
}

impl Incoming<'_> {
    /// Whether more has come.
    fn more(&mut self) -> io::Result<bool> {
        let left = self.until.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        let mut some = [0; 16 << 10];
        let n = self.read(left, &mut some)?;
        self.bytes.extend_from_slice(&some[..n]);
        Ok(n > 0)
    }

    /// Waits for bytes, at most this long, or until another thread ends the connection.
    #[cfg(not(windows))]
    fn read(&mut self, left: Duration, some: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(Some(left))?;
        self.stream.read(some)
    }

    /// The same for Windows, where whoever waits in `read` is not woken when another thread calls `shutdown`: it waits to the end of its time, and its connection counts as long.
    /// So this one looks, pauses, and looks again, at first after half a millisecond and then less often. After `shutdown` the next look fails.
    #[cfg(windows)]
    fn read(&mut self, left: Duration, some: &mut [u8]) -> io::Result<usize> {
        let (until, mut pause) = (Instant::now() + left, Duration::from_micros(500));
        self.stream.set_nonblocking(true)?;
        let read = loop {
            match self.stream.read(some) {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                read => break read,
            }
            let left = until.saturating_duration_since(Instant::now());
            if left.is_zero() {
                break Err(io::ErrorKind::TimedOut.into());
            }
            std::thread::sleep(pause.min(left));
            pause = (pause * 2).min(Duration::from_millis(16));
        };
        // Answers are written as a whole.
        self.stream.set_nonblocking(false)?;
        read
    }

    /// The lines before the empty one; what follows stays in `bytes`.
    fn head(&mut self) -> Result<Vec<String>, String> {
        let end = loop {
            if let Some(end) = self.bytes.windows(4).position(|w| w == b"\r\n\r\n") {
                break end;
            }
            if self.bytes.len() > MAX_HEAD {
                return Err("the head is too long".into());
            }
            if !self.more().map_err(|e| e.to_string())? {
                return Err("the connection ended in the head".into());
            }
        };
        let rest = self.bytes.split_off(end + 4);
        let head = std::mem::replace(&mut self.bytes, rest);
        let head = std::str::from_utf8(&head[..end]).map_err(|_| "the head is not in UTF-8")?;
        Ok(head.split("\r\n").map(str::to_string).collect())
    }

    fn body(&mut self, length: usize) -> Result<String, String> {
        if length > MAX_BODY {
            return Err(format!("a body of more than {MAX_BODY} bytes"));
        }
        while self.bytes.len() < length {
            if !self.more().map_err(|e| e.to_string())? {
                return Err("the connection ended in the body".into());
            }
        }
        self.bytes.truncate(length);
        String::from_utf8(std::mem::take(&mut self.bytes)).map_err(|_| "the body is not in UTF-8".into())
    }
}

fn headers(lines: &[String]) -> Result<Vec<(String, String)>, String> {
    let header = |line: &String| {
        let (name, value) = line.split_once(':').ok_or("a header without `:`")?;
        // A blank before the colon, or a line that goes on from the last one: two readers may differ on it.
        if name.is_empty() || name.contains([' ', '\t']) {
            return Err("a header with a blank in its name");
        }
        Ok((name.to_ascii_lowercase(), value.trim().to_string()))
    };
    lines.iter().map(header).collect::<Result<_, _>>().map_err(str::to_string)
}

fn length(headers: &[(String, String)]) -> Result<Option<usize>, String> {
    let wrong = || "the length of the body is not clear".to_string();
    match header(headers, "content-length").map_err(|()| wrong())? {
        None => Ok(None),
        Some(n) if n.bytes().all(|b| b.is_ascii_digit()) => n.parse().map(Some).map_err(|_| wrong()),
        Some(_) => Err(wrong()),
    }
}

/// The request without its body.
fn request(incoming: &mut Incoming<'_>) -> Result<Request, String> {
    let head = incoming.head()?;
    let mut first = head[0].split(' ');
    let (Some(method), Some(path), Some("HTTP/1.1" | "HTTP/1.0"), None) =
        (first.next(), first.next(), first.next(), first.next())
    else {
        return Err("no request line".into());
    };
    let (method, path) = (method.to_string(), path.to_string());
    let headers = headers(&head[1..])?;
    if header(&headers, "transfer-encoding") != Ok(None) {
        return Err("the body has to come with its length".into());
    }
    Ok(Request { method, path, headers, body: String::new() })
}

/// The number that the other side gave its request (`X-Request-ID`), which the Authorization API 1.0 wants to have back. One that could be taken for more than that is left out.
fn request_id(request: &Request) -> String {
    match request.header("x-request-id") {
        Some(id) if (1..=200).contains(&id.len()) && id.bytes().all(|b| b.is_ascii_graphic()) => {
            format!("X-Request-ID: {id}\r\n")
        }
        _ => String::new(),
    }
}

fn respond(mut stream: &TcpStream, response: &Response, more: &str) -> io::Result<()> {
    let reason = match response.status {
        200 => "OK",
        400 => "Bad Request",
        401 => "Unauthorized",
        404 => "Not Found",
        405 => "Method Not Allowed",
        415 => "Unsupported Media Type",
        503 => "Service Unavailable",
        _ => "Internal Server Error",
    };
    let body = response.body.to_string();
    let head = format!(
        "HTTP/1.1 {} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{more}Connection: close\r\n\r\n",
        response.status,
        body.len()
    );
    stream.write_all((head + &body).as_bytes())?;
    stream.flush()
}

/// What can be said to a request before its body is read, if that is all. With a `token` only who knows it is answered. Without one only this computer may ask, and by a name that
/// nobody else can give it: a page in a browser can reach the service under a name of its own that leads here.
pub fn refuse(token: Option<&str>, paths: &[&str], request: &Request) -> Option<Response> {
    if (&request.method[..], &request.path[..]) == ("GET", "/health") {
        return Some(Response::ok(Json::object([("status", Json::text("ok"))])));
    }
    if let Some(token) = token {
        let given = request.header("authorization").and_then(|value| value.strip_prefix("Bearer "));
        if !given.is_some_and(|given| same(given, token)) {
            return Some(Response::error(401, "the token is missing or wrong"));
        }
    } else if !request.header("host").is_some_and(is_this_computer) {
        return Some(Response::error(403, "without a token only this computer may ask, as localhost"));
    }
    if !paths.contains(&&request.path[..]) {
        return Some(Response::error(404, "there is nothing here"));
    }
    if request.method != "POST" {
        return Some(Response::error(405, "only POST"));
    }
    // A page in a browser cannot send this without being asked first whether it may, and it is not told so.
    let json = request.header("content-type").and_then(|kind| kind.split(';').next());
    if json.map(str::trim) != Some("application/json") {
        return Some(Response::error(415, "only application/json"));
    }
    None
}

/// `localhost`, `127.0.0.1` or `[::1]`, with a port or without.
fn is_this_computer(host: &str) -> bool {
    let name = match host.rsplit_once(':') {
        Some((name, port)) if port.bytes().all(|b| b.is_ascii_digit()) => name,
        _ => host,
    };
    let ip = name.trim_start_matches('[').trim_end_matches(']').parse::<std::net::IpAddr>();
    name.eq_ignore_ascii_case("localhost") || ip.is_ok_and(|ip| ip.is_loopback())
}

/// Compared to its end, so that the time does not tell how much of it was right.
fn same(a: &str, b: &str) -> bool {
    a.len() == b.len() && a.bytes().zip(b.bytes()).fold(0, |all, (a, b)| all | (a ^ b)) == 0
}

/// Whether a service that listens there has to have a token: others than this computer can reach it.
pub fn is_open(listener: &TcpListener) -> bool {
    !listener.local_addr().is_ok_and(|address| address.ip().is_loopback())
}

/// The open connections, and of those that have not yet said what they want a handle to end them, the oldest first.
#[derive(Default)]
struct Open {
    count: usize,
    silent: VecDeque<(u64, Arc<TcpStream>)>,
}

/// Answers each connection on a thread of its own, for ever. `refuse` sees a request before its body is read, and may answer it at once. Who connects and says nothing keeps nobody
/// out: if there are too many connections, the oldest of these is ended.
pub fn serve(
    listener: &TcpListener,
    refuse: impl Fn(&Request) -> Option<Response> + Send + Sync + 'static,
    answer: impl Fn(&Request) -> Response + Send + Sync + 'static,
) {
    let (calls, open) = (Arc::new((refuse, answer)), Arc::new(Mutex::new(Open::default())));
    for (number, stream) in (0u64..).zip(listener.incoming()) {
        let Ok(stream) = stream else { continue };
        let _ = stream.set_write_timeout(Some(PATIENCE));
        let stream = Arc::new(stream);
        let full = {
            let mut open = open.lock().unwrap_or_else(PoisonError::into_inner);
            if open.count >= MAX_CONNECTIONS {
                if let Some((_, oldest)) = open.silent.pop_front() {
                    let _ = oldest.shutdown(Shutdown::Both);
                }
            }
            // Its thread needs a moment to end.
            let full = open.count >= MOST_CONNECTIONS;
            if !full {
                open.count += 1;
                open.silent.push_back((number, stream.clone()));
            }
            full
        };
        if full {
            let _ = respond(&stream, &Response::error(503, "too many connections"), "");
            continue;
        }
        let (calls, done, caller) = (calls.clone(), Done(open.clone(), number), stream.clone());
        let begun = std::thread::Builder::new().spawn(move || {
            let (refuse, answer) = &*calls;
            let mut incoming =
                Incoming { stream: &stream, until: Instant::now() + PATIENCE, bytes: Vec::new() };
            let mut id = String::new();
            let response = request(&mut incoming).and_then(|mut request| {
                id = request_id(&request);
                if let Some(response) = refuse(&request) {
                    return Ok(response);
                }
                drop(done.heard());
                request.body = incoming.body(length(&request.headers)?.unwrap_or(0))?;
                Ok(answer(&request))
            });
            let _ = respond(&stream, &response.unwrap_or_else(|why| Response::error(400, why)), &id);
            // What is still to come is taken a little longer, since a connection that is closed with unread bytes takes the answer with it.
            let _ = stream.shutdown(Shutdown::Write);
            incoming.until = Instant::now() + Duration::from_millis(200);
            while incoming.bytes.len() < MAX_HEAD && incoming.more().unwrap_or(false) {}
        });
        // A system that gives no more threads is no reason to end: this request is refused, and the next may have better luck.
        if begun.is_err() {
            let _ = respond(&caller, &Response::error(503, "no thread for this request"), "");
        }
    }
}

/// A connection that counts as long as this is there: also if the answer panics, and if it got no thread.
struct Done(Arc<Mutex<Open>>, u64);

impl Done {
    fn heard(&self) -> std::sync::MutexGuard<'_, Open> {
        let mut open = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        open.silent.retain(|(number, _)| *number != self.1);
        open
    }
}

impl Drop for Done {
    fn drop(&mut self) {
        self.heard().count -= 1;
    }
}

/// Where a service listens: `http://host:port/path`, without TLS.
#[derive(Clone, Debug, PartialEq)]
pub struct Address {
    host: String,
    port: u16,
    path: String,
}

impl Address {
    pub fn parse(url: &str) -> Result<Address, String> {
        let rest = url.strip_prefix("http://").ok_or_else(|| {
            format!("`{url}` does not begin with http://; for https put a program before the service that adds TLS")
        })?;
        let (place, path) = rest.find('/').map_or((rest, ""), |at| rest.split_at(at));
        let (host, port) = match place.rsplit_once(':') {
            Some((host, port)) if !port.contains(']') => {
                (host, port.parse().map_err(|_| format!("`{port}` is no port"))?)
            }
            _ => (place, 80),
        };
        if host.is_empty() || !url.bytes().all(|b| b.is_ascii_graphic()) || host.contains(['@', '?', '#']) {
            return Err(format!("`{url}` names no host"));
        }
        Ok(Address { host: host.into(), port, path: path.trim_end_matches('/').into() })
    }

    /// Sends the body to this path below the address; the status and the body of the answer, if they come within `time`.
    pub fn post(
        &self,
        path: &str,
        token: Option<&str>,
        body: &Json,
        time: Duration,
    ) -> Result<(u16, String), String> {
        let until = Instant::now() + time;
        let host = self.host.trim_matches(['[', ']']);
        let place =
            (host, self.port).to_socket_addrs().map_err(|e| e.to_string())?.next().ok_or("no such host")?;
        let stream = TcpStream::connect_timeout(&place, time).map_err(|e| e.to_string())?;
        stream.set_write_timeout(Some(time)).map_err(|e| e.to_string())?;
        let body = body.to_string();
        let token = token.map(|t| format!("Authorization: Bearer {t}\r\n")).unwrap_or_default();
        let head = format!(
            "POST {}{path} HTTP/1.1\r\nHost: {}:{}\r\nContent-Type: application/json\r\nAccept: application/json\r\n{token}Content-Length: {}\r\nConnection: close\r\n\r\n",
            self.path,
            self.host,
            self.port,
            body.len()
        );
        (&stream).write_all((head + &body).as_bytes()).map_err(|e| e.to_string())?;
        let mut incoming = Incoming { stream: &stream, until, bytes: Vec::new() };
        let head = incoming.head()?;
        let status =
            head[0].strip_prefix("HTTP/1.").and_then(|l| l.split(' ').nth(1)).and_then(|s| s.parse().ok());
        let headers = headers(&head[1..])?;
        let chunked = match header(&headers, "transfer-encoding") {
            Ok(None) => false,
            Ok(Some(how)) if how.eq_ignore_ascii_case("chunked") => true,
            _ => return Err("an unknown transfer encoding".into()),
        };
        let body = match length(&headers)? {
            Some(length) if !chunked => incoming.body(length)?,
            _ => {
                while incoming.bytes.len() <= MAX_BODY && incoming.more().map_err(|e| e.to_string())? {}
                let bytes = std::mem::take(&mut incoming.bytes);
                let bytes = if chunked { joined(&bytes)? } else { bytes };
                String::from_utf8(bytes).map_err(|_| "the answer is not in UTF-8")?
            }
        };
        Ok((status.ok_or("no status line")?, body))
    }
}

/// The body that comes in these chunks.
fn joined(mut bytes: &[u8]) -> Result<Vec<u8>, String> {
    let wrong = || "the chunks of the answer are wrong".to_string();
    let mut out = Vec::new();
    loop {
        let end = bytes.windows(2).position(|w| w == b"\r\n").ok_or_else(wrong)?;
        let size = std::str::from_utf8(&bytes[..end]).ok().and_then(|s| s.split(';').next());
        let size = size.and_then(|s| usize::from_str_radix(s.trim(), 16).ok()).ok_or_else(wrong)?;
        if size == 0 {
            return Ok(out);
        }
        let chunk = bytes.get(end + 2..).and_then(|b| b.get(..size)).ok_or_else(wrong)?;
        out.extend_from_slice(chunk);
        bytes = bytes[end + 2 + size..].strip_prefix(b"\r\n").ok_or_else(wrong)?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses() {
        let of = |url| Address::parse(url).map(|a| (a.host, a.port, a.path));
        assert_eq!(of("http://openfga:8080/stores/01H/"), Ok(("openfga".into(), 8080, "/stores/01H".into())));
        assert_eq!(of("http://[::1]:7000"), Ok(("[::1]".into(), 7000, String::new())));
        assert_eq!(of("http://[::1]"), Ok(("[::1]".into(), 80, String::new())));
        for wrong in ["https://a", "http://", "http://a:b", "http://a b", "http://me@a", "http://a/\r\nX: y"]
        {
            assert!(of(wrong).is_err(), "{wrong}");
        }
    }

    #[test]
    fn chunks_are_joined() {
        assert_eq!(joined(b"4\r\n{\"a\"\r\n3;x=y\r\n:1}\r\n0\r\n\r\n"), Ok(b"{\"a\":1}".to_vec()));
        for wrong in
            [&b"4\r\nab"[..], b"zz\r\nab\r\n", b"2\r\nabc\r\n0\r\n\r\n", b"ffffffffffffffff\r\na\r\n", b""]
        {
            assert!(joined(wrong).is_err());
        }
    }
}
