verifying "symbolic_all_written_true.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n, int32 i) { requires 0 <= n and n < 4; requires 0 <= i and i < 4; ensures 0 == 0; }
