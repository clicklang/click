verifying "align.rs";

// A value of an abstract type is aligned for it: `alignof(T)` is a term each
// instance reads as its type argument's alignment, so the generic function
// is verified once and each caller proves the alignment at its own type.
fn alignment::peek<T: Copy>(value: &T) -> T {
    views *value;
    requires aligned(value, alignof(T));
    ensures result == *value;
}

fn alignment::peek_u32(x: u32) -> u32 {
    ensures result == x;
}

fn alignment::peek_u64(x: u64) -> u64 {
    ensures result == x;
}
