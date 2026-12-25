verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o, int32 n) { owns o[0..8]; requires aligned(o, 4); } by { step_until(loop(0).entry); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns o[0..8]; initialize by close(); maintain by { step(); step(); close(); } } step_until(function.exit); close(); }
