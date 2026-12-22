//! `unblock` on every system: after a shutdown, a thread blocked in a read and one blocked in a
//! write come back, though the other side neither sends, reads nor closes.

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::mpsc::channel;
use std::time::Duration;

#[test]
fn a_read_and_a_write_that_are_blocked_end_after_the_shutdown() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let ours = Arc::new(TcpStream::connect(listener.local_addr().unwrap()).unwrap());
    let (theirs, _) = listener.accept().unwrap();
    let (ended, ends) = channel();
    let (reader, end) = (ours.clone(), ended.clone());
    std::thread::spawn(move || {
        let _ = (&*reader).read(&mut [0; 16]);
        end.send("read").unwrap();
    });
    let (writer, end) = (ours.clone(), ended);
    std::thread::spawn(move || {
        // In pieces: Windows takes one large write whole.
        while (&*writer).write_all(&[b'x'; 1 << 16]).is_ok() {}
        end.send("write").unwrap();
    });
    // Both are blocked by now: nobody sends, and nobody reads.
    assert!(ends.recv_timeout(Duration::from_millis(500)).is_err());
    ours.shutdown(Shutdown::Both).unwrap();
    let mut left = vec!["read", "write"];
    for _ in 0..100 {
        streamlog_signal::unblock(&ours);
        if let Ok(which) = ends.recv_timeout(Duration::from_millis(50)) {
            left.retain(|l| *l != which);
        }
        if left.is_empty() {
            break;
        }
    }
    assert!(left.is_empty(), "still blocked: {left:?}");
    drop(theirs);
}
