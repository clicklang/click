verifying "long_q_0_true.c";
uint8* back(uint8* b, uint8* u, int64 n) { requires b + n == u; ensures result + n == u; }
int32 f(int64 n) { requires n < 4i64; requires 0i64 <= n; ensures 0 == 0; }
