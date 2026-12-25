verifying "unsigned_char_q_0_true.c";
uint8* back(uint8* b, uint8* u, uint8 n) { requires b + n == u; ensures result + n == u; }
int32 f(uint8 n) { requires n < 4u8; ensures 0 == 0; }
