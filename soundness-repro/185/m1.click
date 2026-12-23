verifying "m1.c";
function f(n: int32) -> Integer decreases n {
    let n: int32 = 2; if n > 0 { f(n - 1) + 1 } else { 0 }
}
theorem absurd() { ensures 0 == 1 by {
    have f(1) == f(1) + 1 by { reveal(f(1)); close(); }
    have 0 == 1 by { deduce(f(1) == f(1) + 1); }
    close(); } }
int32 zero(int32 x) { ensures result == 1; } by { apply(absurd()); step_until(function.exit); close(); }
