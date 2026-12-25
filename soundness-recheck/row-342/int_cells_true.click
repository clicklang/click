verifying "int_cells_true.c";
int32* back(int32* b, int32* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 f(int32 n) { requires 0 <= n and n < 4; ensures result == 1; }
