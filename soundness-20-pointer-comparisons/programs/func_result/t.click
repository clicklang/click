verifying "t.c";
extern int32* find(int32* b, int32 n) { views b[0..n]; requires 0 <= n; ensures exists (k: int32) { 0 <= k and k <= n and result == b + k }; }
int32 f(int32* b, int32 n) { views b[0..n]; requires 0 <= n; ensures result == 0 or result == 1; }
