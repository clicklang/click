int g(int **pp, int *q) { int *r = *pp; *r = 1; *pp = q; **pp = 2; return *r; }
int top(void) { int x = 0; int *a = &x; return g(&a, &x); }
