//! The exports of the WebAssembly module, for `web/streamlog.js`.
//!
//! JavaScript asks for buffers with `sl_alloc`, writes the source and the input lines
//! into them as UTF-8, and calls `sl_call`; the text of the report is then in the buffer
//! that `sl_result` points to, `sl_call`'s value long, and the status is `sl_status`. It
//! frees its buffers with `sl_free`. The module has no imports.

#![allow(unsafe_code)]

use crate::{Report, RunOptions, check, explore, run};
use std::cell::RefCell;
use streamlog_syntax::Syntax;

thread_local! {
    static RESULT: RefCell<Report> = const { RefCell::new(Report { status: 0, text: String::new() }) };
}

/// A buffer of `len` bytes for JavaScript to write into; it frees it with `sl_free`.
#[unsafe(no_mangle)]
pub extern "C" fn sl_alloc(len: usize) -> *mut u8 {
    let mut buffer = Vec::<u8>::with_capacity(len.max(1));
    let ptr = buffer.as_mut_ptr();
    std::mem::forget(buffer);
    ptr
}

/// Frees a buffer that `sl_alloc` gave out, with the length it was asked for.
///
/// # Safety
/// `ptr` and `len` are those of one call of `sl_alloc`, and the buffer is not used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sl_free(ptr: *mut u8, len: usize) {
    // SAFETY: the caller hands back a buffer of `sl_alloc`, which allocated it as a `Vec`
    // of this capacity; its length is 0, so no element is dropped.
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

/// The text in a buffer that JavaScript filled, as a string (invalid UTF-8 replaced).
///
/// # Safety
/// `ptr` points to `len` initialized bytes that stay alive for the call.
unsafe fn text<'a>(ptr: *const u8, len: usize) -> std::borrow::Cow<'a, str> {
    if len == 0 {
        return std::borrow::Cow::Borrowed("");
    }
    // SAFETY: the caller guarantees `len` initialized bytes at `ptr`, alive for the call.
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    String::from_utf8_lossy(bytes)
}

/// Runs one command and keeps its report. `op`: 0 check, 1 run, 2 explore. `flags`: bit 0
/// the KL1-flavoured syntax, bit 1 `--trace`, bit 2 a random schedule with `seed`, bit 3
/// no validation of the states. `limit`: the most steps of a run, or the most states of an
/// exploration (0 for the default). Returns the length of the report's text.
///
/// # Safety
/// `src` and `input` point to `src_len` and `input_len` initialized bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sl_call(
    op: u32,
    src: *const u8,
    src_len: usize,
    input: *const u8,
    input_len: usize,
    flags: u32,
    seed: u32,
    limit: u32,
) -> usize {
    // SAFETY: the caller guarantees both buffers.
    let (src, input) = unsafe { (text(src, src_len), text(input, input_len)) };
    let syntax = if flags & 1 != 0 { Syntax::Kl1 } else { Syntax::Formal };
    let report = match op {
        0 => check(&src, syntax),
        1 => {
            let mut options = RunOptions {
                seed: (flags & 4 != 0).then_some(u64::from(seed)),
                trace: flags & 2 != 0,
                validating: flags & 8 == 0,
                ..RunOptions::default()
            };
            if limit > 0 {
                options.max_steps = limit as usize;
            }
            run(&src, syntax, &input, &options)
        }
        2 => explore(&src, syntax, &input, if limit > 0 { limit as usize } else { 100_000 }),
        _ => Report { status: 64, text: format!("unknown operation {op}\n") },
    };
    let len = report.text.len();
    RESULT.with(|r| *r.borrow_mut() = report);
    len
}

/// The text of the last report.
#[unsafe(no_mangle)]
pub extern "C" fn sl_result() -> *const u8 {
    RESULT.with(|r| r.borrow().text.as_ptr())
}

/// The exit status of the last report.
#[unsafe(no_mangle)]
pub extern "C" fn sl_status() -> u32 {
    RESULT.with(|r| u32::from(r.borrow().status))
}
