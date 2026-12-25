verifying "unsigned_long_q_0_true.c";
uint8* back(uint8* b, uint8* u, uint64 n) { requires b + n == u; ensures result + n == u; }
int32 f(uint64 n) { requires n < 4u64; ensures 0 == 0; }
