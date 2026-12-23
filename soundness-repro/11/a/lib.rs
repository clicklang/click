pub fn stale(n: u32) -> u32 {
    let mut a = 0u32;
    let mut b = n;
    let mut i = 0u32;
    loop {
        a = b;
        b = 0;
        if a == 7 { break; }
        if i == 1 { break; }
        i = 1;
    }
    a
}
