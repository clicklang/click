verifying "index_n_1.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n) { requires 1 <= n and n < 3; ensures 0 == 0; }
