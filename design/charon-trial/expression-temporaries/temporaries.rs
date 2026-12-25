// Values the compiler holds in temporaries of its own: ones no one reads,
// and slices read after their variable is assigned again.
pub fn discarded_quotient(a: u32, b: u32) -> u32 {
    let _ = a / b;
    1
}

pub fn discarded_values(a: u32, b: u32, xs: &[u32]) -> u32 {
    a + b;
    xs[0];
    match a - b {
        _ => 3,
    }
}

pub fn discarded_in_a_loop(n: u32) -> u32 {
    let mut i = 0u32;
    while i < n {
        let _ = 10 / (5 - i);
        i += 1;
    }
    i
}

fn pick(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}

pub fn reassigned_argument(xs: &[u8], ys: &[u8]) -> u8 {
    let mut s = xs;
    pick(s, {
        s = ys;
        0
    })
}

pub fn checked_message(o: Option<u32>, a: u32, b: u32) -> u32 {
    let message = ("a value", a - b);
    o.expect(message.0)
}
