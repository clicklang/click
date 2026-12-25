verifying "u.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
int32 f(int32* s) diverges { owns guarded(s); }
by { step(); with (guarded(s)) { step(); step(); step(); } step_until(function.exit); close(); }
void wrap(int32* p) diverges { consumes uninitialized(p[0..1]); consumes allocation(p, 4); } by { step(); fold(guarded(p)); step(); unfold(guarded(p)); step_until(function.exit); close(); }
int32 run() diverges { ensures result == 0; }
