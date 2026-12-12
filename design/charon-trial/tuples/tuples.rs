pub fn swap(p: (u32, u32)) -> (u32, u32) {
    (p.1, p.0)
}

pub fn first(p: (u32, bool)) -> u32 {
    p.0
}

pub fn pair(x: u32, y: u32) -> (u32, u32) {
    (x, y)
}

pub fn larger(p: (u32, u32)) -> u32 {
    let (a, b) = p;
    if a < b {
        b
    } else {
        a
    }
}

pub fn kept(x: u8, flag: bool) -> u8 {
    let t = (x, flag);
    let copied = t;
    if copied.1 {
        copied.0
    } else {
        0
    }
}

pub fn indexed(xs: &[u16], k: usize) -> u16 {
    let entry = (k, &xs[k]);
    *entry.1
}

pub fn held(x: u32, flag: bool) -> u32 {
    let y = x;
    let pair = (&y, flag);
    *pair.0
}
