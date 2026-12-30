void setv(int *z, int v); void lose(int *z); void inval(int *z); void bump(int *z, int n); void keep(int *z); void split(int *z, int n, int i); void take(int *z, int n); void part(int *z, int n); int look(const int *z);
int f(int *a, int *d, int *e, int i, int j, int n) { int x; x = 0; setv(d + 1, 31); take(d + 1, 1); x = look(d + 3); return a[3]; }
