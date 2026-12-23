int rd(int *p) { return p[5]; }
int f(int *p) { p[5] = 1; return rd(p); }
int run(int *p) { p[5] = 0; return f(p); }
