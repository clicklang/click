verifying "g5.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
resource pair(p: int32*, q: int32*) { owns guarded(p); owns *q; }
int32 f(int32* s, int32* q) { owns pair(s, q); } by { step(); with (pair(s, q)) { observe(guarded(s)); step(); } step_until(function.exit); close(); }
