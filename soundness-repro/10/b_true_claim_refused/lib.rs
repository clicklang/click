struct P { x: u32, y: u32 }
pub fn swap_fields(a: u32, b: u32) -> u32 {
    let mut p = P { x: a, y: b };
    p = P { x: p.y, y: p.x };
    p.y
}
