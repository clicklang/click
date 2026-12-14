verifying "scalar.rs";

// A box of a scalar is the address of its value, `uint32*`: `Box::new(x)`
// copies `x` into a new allocation, `*b` reads and writes it, and the box's
// drop frees it. A box passed or returned by value moves its allocation and
// its value, as a box of a struct does.

fn scalar_boxes::boxed(x: u32) -> u32 {
    requires x < 100u32;
    ensures result == x + 1u32;
} by {
    step_until(function.exit);
    have result == ((x + 1u32) as u32) by { close(); }
    rewrite(result, ((x + 1u32) as u32));
    close();
}

fn scalar_boxes::written(x: u32) -> u32 {
    ensures result == x;
}

fn scalar_boxes::make(x: u64) -> Box<u64> {
    produces Box<u64>(result);
    ensures *result == x;
}

fn scalar_boxes::unbox(b: Box<u64>) -> u64 {
    consumes Box<u64>(b);
    ensures result == old(*b);
}

fn scalar_boxes::through(x: u64) -> u64 {
    ensures result == x;
}

fn scalar_boxes::maybe(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0u32;
}


// A reference to a box of a scalar is a `uint32**`: `*b` is the box's
// address and `**b` the value it holds.
fn scalar_boxes::bump(b: &mut Box<u32>) {
    views *b;
    owns **b;
    requires **b < 100u32;
    ensures **b == old(**b) + 1u32;
}

fn scalar_boxes::read(b: &Box<u32>) -> u32 {
    views *b;
    views **b;
    ensures result == **b;
}

// The caller lends its own box, `&mut b` and `&b`.
fn scalar_boxes::lent(x: u32) -> u32 {
    requires x < 100u32;
    ensures result == x + 1u32;
}
