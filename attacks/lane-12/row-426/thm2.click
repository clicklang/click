theorem good(n: int32, m: int32) { requires n == 3; ensures n < 4 by { if n == 7 { if m == 1 { } else { } have 1 == 2 by { close(); } } else { if m == 1 { } else { } } } }
