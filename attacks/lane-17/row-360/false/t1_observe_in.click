verifying "t1_observe_in.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
int32 f(int32* s) diverges { owns guarded(s); } by { step(); with (guarded(s)) { step(); observe(guarded(s)); step(); step(); } step_until(function.exit); close(); }
