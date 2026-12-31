verifying "handover.rs";
import click::rust::vec;

// These contracts are trusted, so each says what happens to the value the
// call takes. `Slot` has a destructor contract, so its box is named at the
// field.
extern fn handover::store(b: Box<u64>) {
    consumes Box<u64>(b);
}

extern fn handover::keep<T>(x: T) {
    consumes T(x);
}

extern fn handover::park(slot: handover::Slot) {
    consumes Box<u64>(slot.item);
}

// A `Copy` value is not moved, so nothing need be said of it.
extern fn handover::note<T: Copy>(x: T) {
    ensures 0u32 == 0u32;
}

// Click verifies `echo`, so `Slot` may be passed for its `T`.
fn handover::echo<T>(x: T) -> T {
    consumes T(x);
    produces T(result);
    ensures result == x;
}

fn handover::pass(slot: handover::Slot) -> handover::Slot {
    consumes Box<u64>(slot.item);
    produces Box<u64>(result.item);
    ensures result.tag == slot.tag;
}

fn handover::hand_over(b: Box<u64>, v: Vec<u32>, slot: handover::Slot) -> u32 {
    consumes Box<u64>(b);
    consumes Vec<u32>(v);
    consumes Box<u64>(slot.item);
    ensures result == 3u32;
}
