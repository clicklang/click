int *g(void) { int x = 1; return &x; }
int f(void) { int *p = g(); return p != 0; }
