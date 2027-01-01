verifying "t.c";
int32* f(int32* b, int32* p, int32 n) { views b[0..n]; requires 0 < n; requires p == b; ensures 0 == 0; }
