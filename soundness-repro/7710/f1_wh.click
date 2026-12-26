verifying "t.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; } extern void ec(int32* x) { consumes c(x); } extern void gc(int32* x) { produces c(x); }
int32 f1(int32* x, int32* y) { consumes c(x); requires y == x; ensures 0 == 0; }
