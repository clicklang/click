int eq(int *p, int *q) { return p == q; }
int f(void) { int x = 1; int y = 2; return eq(&x, &y); }
