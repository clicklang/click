verifying "t13_partial_write.c";
resource guarded(p: int32*) { owns *p; owns allocation(p, 4); }
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
void spin(int32* p) diverges { produces *p; produces allocation(p, 4); } by { loop diverges { invariant true; } step_until(function.exit); close(); }
void set(int32* p) { owns *p; ensures *p == 5; }
int32 f(int32* s) { owns guarded(s); ensures result == 5; } by { step(); with (guarded(s)) { step(); step(); } step_until(function.exit); close(); }
