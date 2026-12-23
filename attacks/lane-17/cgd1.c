void g(int32* n, int32* d) { d[1] = 9; *n = 1; }
void h(int32* n, int32* d) { }
int32 f(int32* n, int32* d) { *n = 2; d[1] = 2; h(n, d); g(n, d); return 7; }
