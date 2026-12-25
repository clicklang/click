verifying "unsigned_q_0_true.c";
uint8* back(uint8* b, uint8* u, uint32 n) { requires b + n == u; ensures result + n == u; }
int32 f(uint32 n) { requires n < 4u32; ensures 0 == 0; }
