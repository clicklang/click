function f(n: int32) -> Integer
    decreases n
{
    if n <= 0 { 0 } else { (|m: Integer| -> Integer { m + 1 })(f(n - 1)) }
}
theorem one() { ensures f(1) == 1 by { reveal(f(1)); reveal(f(0)); close(); } }
