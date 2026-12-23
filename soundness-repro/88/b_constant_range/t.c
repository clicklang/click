int g(long *q) { return q[1] == 9; }
int f(void *p) { return g(p); }
int run(void) { int x = 1; return f(&x); }
