void init(int *p) { *p = 1; }
int g(int *q) { if (!q) return 0; init(q); int r = *q; return r; }
