verifying "tuples.rs";

// A Rust tuple is a value of Click's tuple datatype: a contract builds one
// with `(a, b)` and reads a component with `t.0`.
fn swap(p: (u32, u32)) -> (u32, u32) {
    ensures result == (p.1, p.0);
}

fn first(p: (u32, bool)) -> u32 {
    ensures result == p.0;
}

fn pair(x: u32, y: u32) -> (u32, u32) {
    ensures result.0 == x;
    ensures result.1 == y;
}

fn larger(p: (u32, u32)) -> u32 {
    ensures result >= p.0;
    ensures result >= p.1;
}

fn kept(x: u8, flag: bool) -> u8 {
    ensures flag implies result == x;
    ensures flag == false implies result == 0u8;
}
