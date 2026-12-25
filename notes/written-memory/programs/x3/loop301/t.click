verifying "t.c";
extern void uc(int32* d) { consumes d[0..1]; produces uninitialized(d[0..1]); }
int32 f(int32* d) { consumes d[0..1]; produces uninitialized(d[0..1]); ensures result == result; } by { step(); step(); step(); step(); loop l { decreases 3 - to_integer(i); invariant 0 <= i and i <= 3; owns d[0..1]; initialize by close(); maintain by { step(); step(); step(); close(); } } step(); close(); }
