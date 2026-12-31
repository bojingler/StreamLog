//! `streamlog replay` (W4; `docs/reference/cli.md`, *Record and replay*): the reference machine
//! along a record of `streamlog run --record`, by `streamlog_psi::replay`, with the inputs
//! of the record read at the program's types.

use streamlog_core::Program;
pub use streamlog_psi::replay::HEADER;

/// Replays the record: `Ok` with a summary if the run is an execution of the reference
/// machine, `Err` with the first step at which it is not.
pub fn replay(prog: &Program, text: &str, max_steps: usize, validating: bool) -> Result<String, String> {
    let input = |v: &str| {
        streamlog_syntax::parse_written_value(prog, v).map(|t| t.strip()).map_err(|d| d.to_string())
    };
    streamlog_psi::replay::replay(prog, text, max_steps, validating, &input)
}
