verifying "scalar.rs";

// A box of a scalar is the address of its value, `uint32*`: `Box::new(x)`
// copies `x` into a new allocation, `*b` reads and writes it, and the box's
// drop frees it. A box passed or returned by value moves its allocation and
// its value, as a box of a struct does.

fn scalar_boxes::boxed(x: u32) -> u32 {
    requires x < 100u32;
    ensures result == x + 1u32;
}

fn scalar_boxes::written(x: u32) -> u32 {
    ensures result == x;
}

fn scalar_boxes::make(x: u64) -> Box<u64> {
    produces allocation(result, sizeof(u64));
    produces *result;
    ensures *result == x;
}

fn scalar_boxes::unbox(b: Box<u64>) -> u64 {
    consumes allocation(b, sizeof(u64));
    consumes *b;
    ensures result == old(*b);
}

fn scalar_boxes::through(x: u64) -> u64 {
    ensures result == x;
}

fn scalar_boxes::maybe(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0u32;
}

