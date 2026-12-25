verifying "F8_uninit.c";
resource guarded(p: int32*) { owns *p; }
extern void take(int32* d) { consumes uninitialized(*d); }
extern void refill(int32* d) { produces uninitialized(*d); }
int32 top(int32* s) { owns guarded(s); ensures result == 0; } by { with (guarded(s)) { step(); step(); step(); step();  } step_until(function.exit); close(); }
