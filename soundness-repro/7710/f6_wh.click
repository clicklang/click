verifying "t.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; } extern void ec(int32* x) { consumes c(x); } extern void gc(int32* x) { produces c(x); }
int32 f6(int32* x, int32 n) { requires n > 0; owns c(x); ensures 0 == 0; } by { step_until(loop(0).entry); loop { owns c(x); decreases n; } step_until(function.exit); close(); }
