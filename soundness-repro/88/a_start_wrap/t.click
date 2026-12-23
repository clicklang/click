verifying "t.c";
extern void c(const uint8* q) { views q[0..1]; ensures true; }
int32 f(int64* b, int32 n) { views b[n..n+1]; requires n == 536870912; ensures result == 0; }
