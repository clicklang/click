pub fn g(x: u32) -> u32 {
    let wide: u128 = x as u128;
    (wide >> 4) as u32
}
pub fn f() -> u32 { g(672) }
