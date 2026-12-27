verifying "k_elem.c";
resource cell(p: int32*) { owns *p; }
resource pr(p: int32*, q: int32*) { owns *p; owns *q; }
resource buf(p: int32*) { owns p[0..2]; }
resource out(p: int32*) { owns cell(p); }
extern void take(int32* p) { consumes *p; }
int32 f(int32* p, int32* q, int32 n) { owns buf(p); ensures 0 == 0; } by { step(); step(); with (buf(p)) { if (n == 0) { loop { decreases 3 - i; invariant i <= 3; } } else { loop { decreases 3 - i; invariant i <= 3; } } } step_until(function.exit); close(); }
