int peek(int *p, int *q) { return p[0]; }
int use(int (*f)(int *, int *), int *p, int *q) { int r = f(p, q); q[0] = 7; return r; }
int top(int *p, int *q) { return use(&peek, p, q); }
int client(void) { int a = 1; int b = 2; top(&a, &b); return b; }
