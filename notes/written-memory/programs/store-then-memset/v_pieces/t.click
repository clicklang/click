verifying "t.c"; resource one(o: uint8*) { owns *o; } resource bx(o: uint8*, n: uint64) { owns *o; owns (o + 1)[0u64..n]; }
void f(uint8* o, uint64 n) { requires 1u64 <= n; requires n <= 1000u64; consumes uninitialized(o[0u64..n + 1u64]); produces bx(o, n); } by {  step_until(function.exit); fold(bx(o, n)); close(); }
