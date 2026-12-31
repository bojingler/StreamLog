//! The encodings of program sources (docs/language/syntax.md, *Lexical rules*): a source that starts
//! with a byte order mark is read in its encoding, one without is UTF-8, and bytes that are
//! no character are an error with their place, through the command line.

use std::path::PathBuf;
use std::process::Command;
use streamlog_syntax::data::{Encoding, encode};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-encodings-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).args(args).output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

/// A root in the KL1-flavoured syntax that includes a file in the formal syntax; both use
/// letters outside ASCII, in names and in a string.
const ROOT: &str = "% events: out!\"größe π\" ✓\n:- include(\"geo.sl\").\n:- ext out : ch(string).\n\
main :- once größe(S), out ! S.\n";
const GEO: &str = "pred größe : −string\ngröße(s) :- s = \"größe π\" . 0\n";

#[test]
fn a_source_with_a_byte_order_mark_is_read_in_its_encoding() {
    let d = dir("marks");
    let cases = [
        ("utf8", Encoding::Utf8, false),
        ("utf8-mark", Encoding::Utf8, true),
        ("utf16le", Encoding::Utf16Le, true),
        ("utf16be", Encoding::Utf16Be, true),
        ("utf32le", Encoding::Utf32Le, true),
        ("utf32be", Encoding::Utf32Be, true),
    ];
    for (name, root_encoding, mark) in cases {
        let sub = d.join(name);
        std::fs::create_dir_all(&sub).unwrap();
        // The included file in another encoding than the root, so that each is read by its own mark.
        let other = if root_encoding == Encoding::Utf16Le { Encoding::Utf32Be } else { Encoding::Utf16Le };
        std::fs::write(sub.join("main.kl1"), encode(ROOT, root_encoding, mark)).unwrap();
        std::fs::write(sub.join("geo.sl"), encode(GEO, other, true)).unwrap();
        let root = sub.join("main.kl1");
        let p = root.to_str().unwrap();
        for args in [&["run", p][..], &["ref", "run", p][..]] {
            assert_eq!(run(args), (Some(0), "out!\"größe π\"\n".into(), String::new()), "{name} {args:?}");
        }
        assert_eq!(run(&["query", p, "größe(S)"]).1, "S = \"größe π\"\n", "{name}");
        let (status, out, _) = run(&["test", p]);
        assert_eq!(status, Some(0), "{name}: {out}");
        // fmt prints text, in UTF-8, whatever the source was read in.
        let (status, printed, _) = run(&["fmt", p]);
        assert_eq!(status, Some(0));
        assert!(printed.contains("main = (∃S:string) once größe(S) . out⟨S⟩ . 0"), "{name}: {printed}");
    }
}

#[test]
fn bytes_that_are_no_character_are_an_error_with_their_place() {
    let d = dir("errors");
    let bad = b":- ext out : ch(int).\nmain :- out ! 1. % \xff\n".to_vec();
    std::fs::write(d.join("bad.kl1"), &bad).unwrap();
    // The root that cannot be read: status 66, as for a file that is not there.
    let (status, _, err) = run(&["check", d.join("bad.kl1").to_str().unwrap()]);
    assert_eq!(status, Some(66));
    assert!(err.contains("the byte 0xFF begins no UTF-8 character at line 2, column 20 (byte 41)"), "{err}");
    // An included file, reported at the include line.
    std::fs::write(d.join("inc.kl1"), ":- include(\"lib.kl1\").\n:- ext out : ch(int).\nmain :- out ! 1.\n")
        .unwrap();
    let mut lib = encode("% lib\n", Encoding::Utf16Le, true);
    lib.extend_from_slice(&[0x00, 0xDC]);
    std::fs::write(d.join("lib.kl1"), lib).unwrap();
    let (status, _, err) = run(&["check", d.join("inc.kl1").to_str().unwrap()]);
    assert_eq!(status, Some(65));
    assert!(
        err.contains("inc.kl1:1:1") && err.contains("0xDC00 is a surrogate without its partner"),
        "{err}"
    );
}
