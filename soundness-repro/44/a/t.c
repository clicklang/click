void f(long *p, int i) { p[i] = 2; }
int g(void) { long a[1]; a[0] = 1; f(a, 536870912); return 0; }
