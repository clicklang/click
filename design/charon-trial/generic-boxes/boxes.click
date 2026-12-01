verifying "boxes.rs";

// A box of an abstract `T` holds its type resource, `Box<T>(b)`: its
// allocation, `sizeof(T)` bytes, possibly 0, and the value `*b`. `boxed`
// and `unboxed` are verified once, with no case split; their callers at
// `u32` and at the zero-sized `Marker` read the contracts at their own type.

fn generic_boxes::boxed<T: Copy>(x: T) -> Box<T> {
    produces Box<T>(result);
    ensures result != 0;
    ensures *result == x;
}

fn generic_boxes::unboxed<T: Copy>(b: Box<T>) -> T {
    consumes Box<T>(b);
    ensures result == old(*b);
}

fn generic_boxes::round_trip(x: u32) -> u32 {
    ensures result == x;
}

fn generic_boxes::marker_trip() {
    ensures true;
}
