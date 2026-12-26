verifying "t.c";
extern void un(uint8* q) { consumes q[0..8]; produces uninitialized(q[0..8]); }
void f(uint8* o, uint8* s) { owns o[0..8]; views s[0..8]; } by { step_until(loop(0).entry); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns o[0..8]; initialize by close(); maintain by { step(); step(); step(); close(); } } step_until(function.exit); close(); }
