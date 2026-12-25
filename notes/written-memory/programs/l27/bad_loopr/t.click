verifying "t.c";
int32 f(int32* p, uint64 n, uint64 c) { owns p[0..n]; owns uninitialized(p[n..c]); requires n <= c; requires c <= 1000; ensures result == result; } by { step(); step(); step(); step(); loop { owns p[0..n]; owns p[n..c]; invariant j <= c; decreases c - j; maintain by { step(); step(); close(); } } step(); close(); }
