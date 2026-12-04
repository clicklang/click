verifying "owned.rs";

// A value of an unbounded type parameter owns what its type owns, `T(x)`:
// `boxed` moves `x` in, consuming `T(x)` from its caller, and the box it
// returns owns it, `Box<T>(result)` holding `T(*result)`. At `u32`, which
// owns nothing, `T(x)` is not written.

fn owned_generics::boxed<T>(x: T) -> Box<T> {
    produces Box<T>(result);
    ensures result != 0;
    ensures *result == x;
}

fn owned_generics::boxed_word(x: u32) -> u32 {
    ensures result == x;
}

// `unboxed` moves the value out of a box it is given: it consumes the
// caller's `Box<T>(b)`, which owns `*b` and `T(*b)`, frees the box, and
// returns `*b` with what it owns. `unboxed_word` gets back the word it boxed.

fn owned_generics::unboxed<T>(b: Box<T>) -> T {
    consumes Box<T>(b);
    ensures result == old(*b);
}

fn owned_generics::unboxed_word(x: u32) -> u32 {
    ensures result == x;
}
