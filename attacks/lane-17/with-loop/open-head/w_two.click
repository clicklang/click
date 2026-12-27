verifying "w_two.c";
resource cell(p: int32*) { owns *p; }
resource two(p: int32*) { owns *p; fact *p == 2; }
extern void take(int32* p) { consumes *p; }
int32 f(int32* p, int32 n) { owns two(p); ensures 0 == 0; } by { step(); step(); with (two(p)) { loop { decreases 3 - i; invariant i <= 3; } } step_until(function.exit); close(); }
