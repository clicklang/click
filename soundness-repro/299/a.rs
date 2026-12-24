#[derive(Clone, Copy)] #[repr(C)] pub struct P { pub x: u64, pub y: u8 }
pub fn t<T: Copy>(a: &mut T, v: T) { *a = v; }
pub fn w() -> u8 { let mut a = P { x: 0, y: 1 }; t(&mut a, P { x: 0, y: 0 }); a.y }
