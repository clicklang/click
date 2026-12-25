verifying "t.c";
resource bn(p: int32*, n: int32) { owns p[0..n]; }
int32 f(int32* p, int32 n) { requires 1 <= n; owns uninitialized(p[0..n]); ensures result == result; } by { fold(bn(p, n)); unfold(bn(p, n)); step(); close(); }
