# The inside of StreamLog

This crate is a part of [StreamLog](https://github.com/bojingler/StreamLog), a concurrent logic language in the
tradition of KL1. It is published because the crates that are meant for others are built from it:

- [`streamlog-host`](https://crates.io/crates/streamlog-host) runs StreamLog programs from a program in Rust,
- [`streamlog`](https://crates.io/crates/streamlog) is the command line.

Do not depend on this crate. It promises nothing: everything in it may change with every version, and the crates of
one version only work with each other.
