int g(int *p, int x) { return p[1]; }
int f(int *p, int x) { p[1] = 2; return g(p, x); }
