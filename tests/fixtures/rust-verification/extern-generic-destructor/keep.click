verifying "keep.rs";

// Refused: at `Slot`, `consumes T(x);` states nothing about the box, so the
// caller below would still own what it moved.
extern fn keeping::keep<T>(x: T) {
    consumes T(x);
}

fn keeping::hand_over(slot: keeping::Slot) -> u32 {
    owns Box<u64>(slot.item);
    ensures result == 3u32;
}
