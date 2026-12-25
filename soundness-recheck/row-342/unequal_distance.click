verifying "unequal_distance.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n, int32 m) { requires 0 <= n and n < 4; requires m == n; requires 1 <= n; ensures 0 == 0; }
