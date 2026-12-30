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

fn handover::hand_over(b: Box<u64>, v: Vec<u32>, slot: handover::Slot) -> u32 {
    consumes Box<u64>(b);
    consumes Vec<u32>(v);
    consumes Box<u64>(slot.item);
    ensures result == 3u32;
}
