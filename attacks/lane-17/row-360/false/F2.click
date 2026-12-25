verifying "F2.c";
abstract resource stash();
resource guarded(p: int32*) { owns *p; }
extern void take(int32* d) { consumes *d; produces stash(); ensures *d == 3; }
extern void poke() { owns stash(); }
extern void refill(int32* d) { consumes stash(); produces *d; }
int32 top(int32* s) { owns guarded(s); ensures result == 3; } by { with (guarded(s)) { step(); step(); step(); step(); step();  } step_until(function.exit); close(); }
