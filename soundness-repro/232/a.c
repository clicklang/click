static int *g(void) { int v = 3; return &v; }
int f(void) { return g() != 0; }
