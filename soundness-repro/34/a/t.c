int g(int *p) { int c[2]; c[0]=1; return p == c; }
int f(void) { int a[2]; a[0]=1; return g(a+2); }
