//! Records the commit a build is made from, for `streamlog --version`: the abbreviated hash of `HEAD`, in a package from
//! crates.io the commit it was made of, or `unknown`.

use std::path::Path;
use std::process::Command;

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8(out.stdout).ok()?.trim().to_string();
    (!text.is_empty()).then_some(text)
}

/// The commit that `cargo publish` wrote into the package, if this is one. Git is not asked then: the directory where
/// Cargo unpacks a package may lie in a repository of the user's own.
fn published() -> Option<String> {
    let text = std::fs::read_to_string(".cargo_vcs_info.json").ok()?;
    let hash = text.split_once("\"sha1\"")?.1.split('"').nth(1)?;
    hash.get(..7).map(str::to_string)
}

fn main() {
    if let Some(commit) = published() {
        println!("cargo:rustc-env=STREAMLOG_COMMIT={commit}");
        println!("cargo:rerun-if-changed=build.rs");
        return;
    }
    let commit = git(&["rev-parse", "--short=7", "HEAD"]).unwrap_or_else(|| "unknown".to_string());
    println!("cargo:rustc-env=STREAMLOG_COMMIT={commit}");
    println!("cargo:rerun-if-changed=build.rs");
    // Run again when `HEAD` moves: a new commit, a checkout.
    if let Some(dir) = git(&["rev-parse", "--absolute-git-dir"]) {
        let dir = Path::new(&dir);
        let mut watched = vec![dir.join("HEAD"), dir.join("packed-refs")];
        if let Some(branch) = git(&["symbolic-ref", "-q", "HEAD"]) {
            watched.push(dir.join(branch));
        }
        for path in watched.iter().filter(|p| p.exists()) {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
}
