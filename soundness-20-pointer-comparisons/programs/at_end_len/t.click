verifying "t.c";
int32 f(int32* b, int32 i, int32 n) { views b[0..n]; requires 0 <= i and i <= n; ensures result == 0 or result == 1; }
