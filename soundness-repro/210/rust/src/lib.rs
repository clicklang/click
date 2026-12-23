pub trait Sh { fn get(&mut self); }
pub struct Sq { p: *mut i32, k: i32 }
pub struct H { p: *mut i32 }
impl Sh for Sq { fn get(&mut self) {} }
pub fn f(s: &mut dyn Sh, q: &mut H) { unsafe { *q.p = 9; } s.get(); }
pub fn t(s: &mut Sq, h: &mut H) -> i32 { f(s, h); unsafe { *h.p } }
