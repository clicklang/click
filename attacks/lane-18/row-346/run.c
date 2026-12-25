void put(int *n, int *d) { d[1] = 9; }
void f(int *n, int *d, int *slot) { *n = 2; put(n, d); }
int go(int *n, int *a, int *s) { *n = 1; *s = 4; f(n, a, s); return *s; }
int run(void) { int n; int a[2]; n = 1; a[0] = 3; a[1] = 4; return go(&n, a, &a[1]); }

