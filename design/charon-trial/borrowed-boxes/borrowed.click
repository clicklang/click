verifying "borrowed.rs";

// A reference to a box points at the box's address. `*b` is that address,
// and `b.value` reads the field of the struct the box holds, as Rust's
// auto-dereference does.
fn borrowed_boxes::read(b: &Box<borrowed_boxes::Cell>) -> u32 {
    views *b;
    views b.value;
    ensures result == b.value;
}

fn borrowed_boxes::bump(b: &mut Box<borrowed_boxes::Cell>) {
    views *b;
    owns b.value;
    requires b.value < 100u32;
    ensures b.value == old(b.value) + 1u32;
}

// The caller lends its own box, `&mut b` and `&b`.
fn borrowed_boxes::owner(x: u32) -> u32 {
    requires x < 100u32;
    ensures result == x + 1u32;
}
