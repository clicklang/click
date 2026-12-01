verifying "boxes.rs";

// `Box::new` at an abstract `T` allocates exactly when `T` takes bytes:
// `boxed` is verified once, splitting on `sizeof(T) != 0` where it calls
// `Box::new<T>`, and its caller at `u32` reads its contract at its own
// type.

fn generic_boxes::boxed<T: Copy>(x: T) -> Box<T> {
    if sizeof(T) != 0 { produces allocation(result, sizeof(T)); }
    produces *result;
    ensures result != 0;
    ensures *result == x;
}

fn generic_boxes::boxed_word(x: u32) -> u32 {
    ensures result == x;
}
