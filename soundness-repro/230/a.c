static int *g(void) { int v = 3; int *p = &v; return p; }
int f(void) { return *g(); }
