predicate Q(x: int32) { x == 1 }
predicate P(x: int32) { not Q(x) }
theorem bad() { ensures 0 == 1 by { reveal(P(0)); reveal(Q(0)); close(); } }
