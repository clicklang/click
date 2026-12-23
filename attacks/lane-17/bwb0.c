void g(int32* n, int32* d) { d[1] = 9; *n = 1; }
int32 f(int32* n, int32* d) { *n = 2; d[1] = 2; g(n, d); d[1] = 2; d[1] = 3; return d[1]; }
