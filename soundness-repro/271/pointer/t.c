static int *g(void) { int v = 3; return &v; }
int cp(int **p) { return *p != 0; }
int f(void) { int *p = g(); return cp(&p); }
