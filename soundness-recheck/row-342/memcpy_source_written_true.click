verifying "memcpy_source_written_true.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n) { requires 0 <= n and n < 4; ensures result == 1; }
