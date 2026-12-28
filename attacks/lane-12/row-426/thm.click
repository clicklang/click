theorem bad(n: int32, m: int32) { ensures 1 == 2 by { if n == 7 { if m == 1 { } else { } have 1 == 2 by { close(); } } else { if m == 1 { } else { } have 1 == 2 by { close(); } } } }
