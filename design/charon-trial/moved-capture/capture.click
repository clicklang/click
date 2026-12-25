verifying "capture.rs";

contract fn Adds(y: i32) -> i32 {
    let amount: i32;
    requires -100 <= y and y <= 100;
    requires 0 <= amount and amount <= 100;
    ensures result == y + amount;
}

fn moved_capture::apply(f: &dyn Fn(i32) -> i32, x: i32) -> i32 {
    requires Adds(f, { amount: 5 });
    requires x == 10;
    ensures result == 15;
}

fn moved_capture::reassigned_capture.statement(1).initializer(y: i32) -> i32 {
    requires -100 <= y and y <= 100;
    requires 0 <= k and k <= 100;
    ensures result == y + k;
}

// The closure keeps the 5 it copied; the variable is 1 when it is passed.
fn moved_capture::reassigned_capture() -> i32 {
    ensures result == 16;
}
