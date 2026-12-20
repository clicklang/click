pub fn shrink(x: u32) -> u32 {
    ((x as u128) >> 4) as u32
}

pub fn unused(x: u32) -> u32 {
    x
}
