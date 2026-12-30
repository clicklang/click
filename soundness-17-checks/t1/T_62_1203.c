void setv(int *z, int v); void lose(int *z); void inval(int *z); void bump(int *z, int n); void keep(int *z); void split(int *z, int n, int i); void take(int *z, int n); void part(int *z, int n); int look(const int *z);
int f(int *a, int *d, int *e, int i, int j, int n) { int x; x = 0; bump(d + 2, i); setv(d + 3, 77); part(a + 1, 1); return d[4]; }
