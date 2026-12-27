verifying "w_match.c";
resource cell(p: int32*) { owns *p; }
resource two(p: int32*) { owns *p; fact *p == 2; }
extern void take(int32* p) { consumes *p; }
int32 f(int32* p, int32 n) { owns cell(p); ensures 0 == 0; } by { step(); step(); with (cell(p)) { have 0 == 0 by close(); loop { decreases 3 - i; invariant i <= 3; } } step_until(function.exit); close(); }
