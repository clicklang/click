fn apply(f: &dyn Fn(i32) -> i32, x: i32) -> i32 {
    f(x)
}

pub fn reassigned_capture() -> i32 {
    let mut k = 5;
    let add = move |y| y + k;
    k = 1;
    apply(&add, 10) + k
}
