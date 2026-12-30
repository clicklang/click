void setv(int *z, int v); void lose(int *z); void inval(int *z); void bump(int *z, int n); void keep(int *z); void split(int *z, int n, int i); void take(int *z, int n); void part(int *z, int n); int look(const int *z);
int f(int *a, int *d, int *e, int i, int j, int n) { int x; x = 0; split(d + 2, 3, 1); split(d + 2, 3, i); setv(a + 1, 88); return d[0]; }
