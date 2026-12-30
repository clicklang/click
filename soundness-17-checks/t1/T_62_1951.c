void setv(int *z, int v); void lose(int *z); void inval(int *z); void bump(int *z, int n); void keep(int *z); void split(int *z, int n, int i); void take(int *z, int n); void part(int *z, int n); int look(const int *z);
int f(int *a, int *d, int *e, int i, int j, int n) { int x; x = 0; a[i] = 49; split(a + 1, 3, 2); setv(a + 4, 58); return d[1]; }
