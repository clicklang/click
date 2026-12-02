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
