pub fn rebind(x: i32) -> i32 {
    let x = x + 1;
    let mut y = x;
    y = y + x;
    y
}
pub fn repoint(p: &mut i32, q: &mut i32) -> i32 {
    let p = &mut *q;
    *p = 9;
    let mut y = *p;
    y = y + 1;
    y
}
pub fn count(n: i32) -> i32 {
    let n = n + 1;
    let mut i = 0;
    while i < n {
        i = i + 1;
    }
    i
}

/// The arm's `x` hides the parameter it matches.
pub fn or_zero(x: Option<i32>) -> i32 {
    if let Some(x) = x { x } else { 0 }
}

/// Two locals share the name of the value that is matched.
pub fn second(a: Option<i32>, b: Option<i32>) -> i32 {
    let x = a;
    let x = match x {
        Some(_) => b,
        None => x,
    };
    match x {
        Some(v) => v,
        None => 0,
    }
}

/// The hidden parameter and the local that hides it are both slices.
pub fn head(bytes: &[u8]) -> u32 {
    let (bytes, _rest) = bytes.split_at(4);
    let val = bytes[1] as u32;
    val
}
