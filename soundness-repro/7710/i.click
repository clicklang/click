verifying "i.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 8); owns q[0..2]; }
void ec(int32* x) { consumes c(x); } by { let { q: y } = unfold(c(x)); have y == x by close(); step_until(function.exit); close(); }
int32 f(int32* r, int32* s) { consumes c(r); requires s == r + 1; ensures result == 7; }
