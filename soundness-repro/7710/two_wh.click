verifying "t.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; } extern void ec(int32* x) { consumes c(x); } extern void gc(int32* x) { produces c(x); } resource o(x: int32*) { owns c(x); } extern void eo2(int32* x) { consumes o(x); }
int32 f0(int32* x) { consumes c(x); ensures 0 == 0; }
