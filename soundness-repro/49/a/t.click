verifying "lib.rs";
impl Drop for dropgen::Guard {
    fn drop(&mut self) {
        requires separate(memory(*self), memory(self.slot[0..1]));
        owns self.slot;
        owns *self.slot;
        ensures self.slot == old(self.slot); ensures *self.slot == 42;
    }
}
fn dropgen::discard<T>(x: T) { ensures true; }
fn dropgen::caller(slot: &mut i32) { ensures *slot == 5; }
