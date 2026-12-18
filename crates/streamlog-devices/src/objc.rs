//! The Objective-C runtime, for the Apple APIs (Metal, Core ML): messages, owned objects,
//! autorelease pools, strings, numbers, arrays, and blocks.
//!
//! A message is sent by calling `objc_msgSend` through a function pointer of the exact C
//! type of the method, which is how compiled Objective-C does it. There is no dependency.
//!
//! **Ownership.** Objects returned by a method whose name begins with `new`, `alloc`,
//! `copy` or `init`, or retained here, are owned by the caller; [`Object`] releases them
//! when it is dropped. Everything else is autoreleased and lives until the autorelease
//! pool that surrounds its use ([`Pool`]) is popped.
//!
//! **Blocks.** Core ML reports the end of a load to a completion handler, a block. A block
//! is a C structure with a known layout (the block ABI of Clang): [`Handler`] writes one by
//! hand, on the stack. The method copies it before it returns (`Block_copy` moves a stack
//! block to the heap by copying its bytes) and calls the copy once.

use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::Duration;

pub type Id = *mut c_void;
pub type Sel = *const c_void;

#[link(name = "objc")]
unsafe extern "C" {
    /// Never called at this type: every call goes through a pointer of the method's type.
    pub unsafe fn objc_msgSend();
    pub unsafe fn sel_registerName(name: *const c_char) -> Sel;
    pub unsafe fn objc_getClass(name: *const c_char) -> Id;
    unsafe fn objc_autoreleasePoolPush() -> *mut c_void;
    unsafe fn objc_autoreleasePoolPop(pool: *mut c_void);
}

// The isa of a block on the stack, in libSystem (libclosure).
unsafe extern "C" {
    static _NSConcreteStackBlock: *const c_void;
}

#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {}

/// Sends a message: `send!(obj, c"selector:with:", arg => Type, … ; Ret)`.
///
/// The caller guarantees that `obj` is a live object (or null: a message to nil returns
/// zero) that responds to the selector with exactly this C signature.
macro_rules! send {
    ($obj:expr, $sel:expr $(, $arg:expr => $ty:ty)* ; $ret:ty) => {{
        let f: unsafe extern "C" fn($crate::objc::Id, $crate::objc::Sel $(, $ty)*) -> $ret =
            std::mem::transmute($crate::objc::objc_msgSend as unsafe extern "C" fn());
        f($obj, $crate::objc::sel_registerName($sel.as_ptr()) $(, $arg)*)
    }};
}
pub(crate) use send;

/// An Objective-C object that this program owns one reference to.
pub struct Object(pub Id);

impl Object {
    /// An object the caller owns, or the reason why there is none.
    pub fn owned(raw: Id, what: &str) -> Result<Object, String> {
        if raw.is_null() { Err(format!("{what} could not be created")) } else { Ok(Object(raw)) }
    }

    /// One more reference to an object the caller does not own (an autoreleased one, or
    /// one passed to a handler), so that it outlives its pool.
    ///
    /// # Safety
    /// `raw` is nil or a live object.
    pub unsafe fn retained(raw: Id, what: &str) -> Result<Object, String> {
        // SAFETY: every object responds to `retain`, which returns the receiver.
        Object::owned(unsafe { send!(raw, c"retain"; Id) }, what)
    }
}

impl Drop for Object {
    fn drop(&mut self) {
        // SAFETY: the object is live, because this value owns a reference to it, and
        // every object responds to `release`, which takes no argument and returns nothing.
        unsafe { send!(self.0, c"release"; ()) }
    }
}

// SAFETY: the objects kept in an `Object` are Metal devices, command queues, libraries,
// pipeline states and buffers, and Core ML models. Metal documents the first four as usable
// from any thread, and the memory of a buffer is only touched under the lock of its device;
// a Core ML model is only used under the lock of its size (`ane.rs`).
unsafe impl Send for Object {}
// SAFETY: as above.
unsafe impl Sync for Object {}

/// An autorelease pool for the current scope.
pub struct Pool(*mut c_void);

impl Pool {
    pub fn new() -> Pool {
        // SAFETY: pushing a pool has no precondition.
        Pool(unsafe { objc_autoreleasePoolPush() })
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: the token came from the matching push on this thread, and pools are
        // dropped in the reverse order of their creation because they are scoped values.
        unsafe { objc_autoreleasePoolPop(self.0) }
    }
}

/// The class of that name, or the reason why the system has none.
pub fn class(name: &CStr) -> Result<Id, String> {
    // SAFETY: the name is NUL-terminated; the function returns the class or nil.
    let class = unsafe { objc_getClass(name.as_ptr()) };
    if class.is_null() {
        Err(format!("the system has no class `{}`", name.to_string_lossy()))
    } else {
        Ok(class)
    }
}

/// An `NSString` with the given text.
pub fn ns_string(text: &str) -> Result<Object, String> {
    let text = CString::new(text).map_err(|_| "the text contains a NUL byte".to_string())?;
    let class = class(c"NSString")?;
    // SAFETY: `alloc` returns an owned, uninitialized instance; `initWithUTF8String:` takes
    // a NUL-terminated string, copies it and returns the owned object (or nil).
    let string = unsafe {
        let raw = send!(class, c"alloc"; Id);
        send!(raw, c"initWithUTF8String:", text.as_ptr() => *const c_char; Id)
    };
    Object::owned(string, "an NSString")
}

/// An autoreleased `NSNumber` holding an integer. The caller holds a pool.
pub fn ns_integer(n: isize) -> Result<Id, String> {
    let class = class(c"NSNumber")?;
    // SAFETY: `numberWithInteger:` takes an NSInteger and returns an autoreleased number.
    let number = unsafe { send!(class, c"numberWithInteger:", n => isize; Id) };
    if number.is_null() { Err("an NSNumber could not be created".into()) } else { Ok(number) }
}

/// An autoreleased `NSArray` of the objects, which it retains. The caller holds a pool.
pub fn ns_array(objects: &[Id]) -> Result<Id, String> {
    let class = class(c"NSArray")?;
    // SAFETY: `arrayWithObjects:count:` takes a C array of `count` live objects and returns
    // an autoreleased array that retains them.
    let array = unsafe {
        send!(class, c"arrayWithObjects:count:", objects.as_ptr() => *const Id, objects.len() => usize; Id)
    };
    if array.is_null() { Err("an NSArray could not be created".into()) } else { Ok(array) }
}

/// The objects of an `NSArray`, not retained: they live as long as the array.
///
/// # Safety
/// `array` is nil or a live `NSArray`.
pub unsafe fn elements(array: Id) -> Vec<Id> {
    // SAFETY: `count` returns an NSUInteger and `objectAtIndex:` the element at an index
    // below it; a message to nil returns zero.
    unsafe {
        let n = send!(array, c"count"; usize);
        (0..n).map(|i| send!(array, c"objectAtIndex:", i => usize; Id)).collect()
    }
}

/// The integers of an `NSArray` of `NSNumber`s.
///
/// # Safety
/// `array` is nil or a live `NSArray` of `NSNumber`s.
pub unsafe fn integers(array: Id) -> Vec<isize> {
    // SAFETY: by the contract; `integerValue` returns an NSInteger.
    unsafe { elements(array).into_iter().map(|n| send!(n, c"integerValue"; isize)).collect() }
}

/// Whether `object` is an instance of the class of that name or of a subclass; false if the
/// system has no such class.
///
/// # Safety
/// `object` is nil or a live object.
pub unsafe fn is_a(object: Id, name: &CStr) -> bool {
    let Ok(class) = class(name) else { return false };
    // SAFETY: every object responds to `isKindOfClass:`, which returns a BOOL.
    unsafe { send!(object, c"isKindOfClass:", class => Id; i8) != 0 }
}

/// The text of an `NSString`; empty for nil.
///
/// # Safety
/// `string` is nil or a live `NSString`.
pub unsafe fn text_of(string: Id) -> String {
    if string.is_null() {
        return String::new();
    }
    // SAFETY: `UTF8String` returns a NUL-terminated string that lives as long as the
    // receiver, which the caller keeps alive across this call; it is copied at once.
    unsafe {
        let utf8 = send!(string, c"UTF8String"; *const c_char);
        if utf8.is_null() { String::new() } else { CStr::from_ptr(utf8).to_string_lossy().into_owned() }
    }
}

/// What an `NSError` says; a default for nil.
///
/// # Safety
/// `error` is nil or a live `NSError`, and the caller holds a pool.
pub unsafe fn describe(error: Id) -> String {
    if error.is_null() {
        return "no reason was given".into();
    }
    // SAFETY: `localizedDescription` takes no argument and returns an autoreleased
    // `NSString`; the caller holds an autorelease pool.
    unsafe { text_of(send!(error, c"localizedDescription"; Id)) }
}

/// The descriptor of a block without copy and dispose helpers: its size.
#[repr(C)]
struct Descriptor {
    reserved: usize,
    size: usize,
}

/// A block literal, as Clang lays it out, with one captured pointer.
#[repr(C)]
pub struct Block {
    isa: *const c_void,
    flags: c_int,
    reserved: c_int,
    invoke: *const c_void,
    descriptor: *const Descriptor,
    /// The captured value: what the invoke function reads.
    pub context: *const c_void,
}

static DESCRIPTOR: Descriptor = Descriptor { reserved: 0, size: size_of::<Block>() };

impl Block {
    /// A block on the stack that calls `invoke` with itself first, then the arguments of the
    /// block's type; `invoke` must have exactly that C type. Its captured value is copied
    /// with the block's bytes, so it must not need a destructor.
    pub fn new(invoke: *const c_void, context: *const c_void) -> Block {
        Block {
            // Only the address of the symbol is taken, which needs no `unsafe`.
            isa: (&raw const _NSConcreteStackBlock).cast(),
            flags: 0,
            reserved: 0,
            invoke,
            descriptor: &DESCRIPTOR,
            context,
        }
    }
}

/// What a completion handler of type `void (^)(id result, NSError *error)` delivers: the
/// result, retained, or what the error says.
type Outcome = Result<Object, String>;

/// The slot a completion handler fills.
pub struct Waiter {
    outcome: Mutex<Option<Outcome>>,
    done: Condvar,
}

/// The invoke function of a completion handler.
extern "C" fn completed(block: *mut Block, result: Id, error: Id) {
    let _pool = Pool::new();
    // SAFETY: the block is the copy that the method made of a block built by
    // [`Handler::new`]; its captured value is the pointer of one reference to a `Waiter`,
    // given away to this call, which the method makes once.
    let waiter = unsafe { Arc::from_raw((*block).context.cast::<Waiter>()) };
    let outcome = if result.is_null() {
        // SAFETY: `error` is nil or a live NSError, and a pool is held.
        Err(unsafe { describe(error) })
    } else {
        // SAFETY: `result` is a live object for the duration of the call.
        unsafe { Object::retained(result, "the result") }
    };
    *waiter.outcome.lock().unwrap_or_else(PoisonError::into_inner) = Some(outcome);
    waiter.done.notify_all();
}

/// A completion handler of type `void (^)(id result, NSError *error)` and the means to
/// wait for its call.
pub struct Handler {
    waiter: Arc<Waiter>,
    pub block: Block,
}

impl Handler {
    pub fn new() -> Handler {
        let waiter = Arc::new(Waiter { outcome: Mutex::new(None), done: Condvar::new() });
        // One reference for the call of the handler, which takes it back (`completed`).
        let context = Arc::into_raw(waiter.clone()).cast::<c_void>();
        let invoke = completed as extern "C" fn(*mut Block, Id, Id);
        Handler { waiter, block: Block::new(invoke as *const c_void, context) }
    }

    /// The result, once the handler has been called; an error if that takes longer than
    /// `limit`. A handler never called keeps its reference to the waiter: a small leak, not
    /// a dangling pointer.
    pub fn wait(self, limit: Duration, what: &str) -> Outcome {
        let slot = self.waiter.outcome.lock().unwrap_or_else(PoisonError::into_inner);
        let (mut slot, timeout) = self
            .waiter
            .done
            .wait_timeout_while(slot, limit, |o| o.is_none())
            .unwrap_or_else(PoisonError::into_inner);
        if timeout.timed_out() {
            return Err(format!("{what} did not finish within {} s", limit.as_secs()));
        }
        slot.take().unwrap_or_else(|| Err(format!("{what} gave no result")))
    }
}
