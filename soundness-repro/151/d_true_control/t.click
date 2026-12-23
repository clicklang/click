verifying "t.c";
predicate P(q: int32*) { q[0] == 1 }
void w(int32* p) { owns p[0..1]; ensures P(p); } by { step_until(function.exit); reveal(P(p)); close(); }
