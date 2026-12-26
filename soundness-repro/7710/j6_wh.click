verifying "v.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; } extern void ec(int32* x) { consumes c(x); }
int32 j6(int32* x, int32 n) { consumes c(x); ensures result == 0; } by { if n > 0 { step(); step(); } else { step(); step(); } step_until(function.exit); close(); }
