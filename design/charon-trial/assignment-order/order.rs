// Assignments whose operands are read before the places they overwrite.
pub struct Pair {
    pub x: u32,
    pub y: u32,
}

pub fn swap(a: u32, b: u32) -> u32 {
    let mut p = Pair { x: a, y: b };
    p = Pair { x: p.y, y: p.x };
    p.y
}

pub fn swap_through_a_borrow(a: u32, b: u32) -> u32 {
    let mut p = Pair { x: a, y: b };
    let old = &p;
    p = Pair { x: old.y, y: old.x };
    p.y
}

pub fn take_then_test(n: u32) -> u32 {
    let mut taken = 0u32;
    let mut held = n;
    let mut i = 0u32;
    loop {
        taken = held;
        held = 0;
        if taken == 7 {
            break;
        }
        if i == 1 {
            break;
        }
        i = 1;
    }
    taken
}
