pub struct Guard<'a> { slot: &'a mut i32 }
impl Drop for Guard<'_> { fn drop(&mut self) { *self.slot = 42; } }
pub fn discard<T>(x: T) { let _ = x; }
pub fn caller(slot: &mut i32) { *slot = 5; let g = Guard { slot }; discard(g); }
