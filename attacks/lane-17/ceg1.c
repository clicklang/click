void tc(int32* p) { *p = 6; }
int32 f(int32* h) { int32* x; int32* y; int32 r; x = malloc(4); if (x == 0) { return 0; } *x = 5; unsigned long u; u = (unsigned long)x; tc(h); free(x); y = malloc(4); if (y == 0) { return 0; } if ((unsigned long)y == u) { free(y); return 5; } free(y); return 7; }
