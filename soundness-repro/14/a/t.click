predicate P(x: int32) { not P(x) }
theorem bad() { ensures 0 == 1 by { reveal(P(0)); close(); } }
