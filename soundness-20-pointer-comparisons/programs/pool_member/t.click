verifying "t.c";
int32 f(struct pool* p, int32* x) { views *p; views (p->base)[0..4]; ensures result == 0 or result == 1; } by { step(); step(); loop { decreases 4 - i; invariant 0 <= i and i <= 4; } step_until(function.exit); close(); }
