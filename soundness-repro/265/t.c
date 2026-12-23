static int *g(void) { int v = 3; return &v; }
int cnz(int *p) { return p != 0; }
int f(void) { return cnz(g()); }
