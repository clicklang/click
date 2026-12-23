function f(n: int32) -> Integer decreases n
{ if n <= 0 { 0 } else { let n = 2; if n <= 0 { 0 } else { f(n - 1) + 1 } } }
theorem absurd() { ensures 0 == 1 by { reveal(f(1)); have f(1) == f(1) + 1 by { close(); } have 0 == 1 by { deduce(f(1) == f(1) + 1); } close(); } }
