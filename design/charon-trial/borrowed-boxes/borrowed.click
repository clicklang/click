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

// A reference to an option points at the slot that stores the enum.
// Storing through it drops the box it held: the callee consumes the option's
// type resource, and produces it again for what it stores.
fn borrowed_boxes::clear(o: &mut Option<Box<borrowed_boxes::Cell>>) {
    owns *o;
    consumes Option<Box<borrowed_boxes::Cell>>(*o);
    ensures *o == Option<Box<borrowed_boxes::Cell>>::None;
} by {
    match *o {
        Option::None => {
            unfold(Option<Box<borrowed_boxes::Cell>>(*o));
            step_until(function.exit);
        },
        Option::Some(ptr) => {
            unfold(Option<Box<borrowed_boxes::Cell>>(*o));
            unfold(Box<borrowed_boxes::Cell>(ptr));
            step_until(function.exit);
        },
    }
}

// Here the mutable reference supplies the slot and both type-resource clauses.
fn borrowed_boxes::set(o: &mut Option<Box<borrowed_boxes::Cell>>, x: u32) {
    ensures *o != Option<Box<borrowed_boxes::Cell>>::None;
    ensures (match *o { Option::Some(b) => b.value, Option::None => 0u32 }) == x;
} by {
    match *o {
        Option::None => {
            unfold(Option<Box<borrowed_boxes::Cell>>(*o));
            step_until(function.exit);
        },
        Option::Some(ptr) => {
            unfold(Option<Box<borrowed_boxes::Cell>>(*o));
            unfold(Box<borrowed_boxes::Cell>(ptr));
            step_until(function.exit);
        },
    }
}

// The caller holds its box's pieces; it folds them into the option's type
// resource that `clear` consumes.
fn borrowed_boxes::cleared(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    fold(Box<borrowed_boxes::Cell>(statement(0).call(0).result));
    have o == Option<Box<borrowed_boxes::Cell>>::Some(statement(0).call(0).result);
    fold(Option<Box<borrowed_boxes::Cell>>(o));
    step_until(function.exit);
}
