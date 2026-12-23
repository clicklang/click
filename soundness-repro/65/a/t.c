int g(int *p) { return p[5]; }
int f(int *p) { p[5] = 1; return g(p); }
