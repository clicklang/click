verifying "loop_drops_through_owns_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(int32 n) { requires 0 <= n and n < 100; owns box(0); } by { step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; owns box(0); } step_until(function.exit); close(); }
