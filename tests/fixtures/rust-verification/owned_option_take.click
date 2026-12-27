verifying "slot.rs";

fn owned_options::take<T>(slot: &mut Option<Box<T>>) -> Option<Box<T>> {
    ensures result == old(*slot);
    ensures *slot == Option<Box<T>>::None;
}
