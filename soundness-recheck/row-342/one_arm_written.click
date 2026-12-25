verifying "one_arm_written.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n, int32 c) { requires 0 <= n and n < 4; ensures 0 == 0; }
