void g(int *p, unsigned long n);
int f(int *p, unsigned long n) { g(p, n); int r = p[0]; return r; }
