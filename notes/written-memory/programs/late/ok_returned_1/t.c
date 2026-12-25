int *mk(int n);
int g(int n) { int *q = mk(n); if (!q) return 0; int r = *q; return r; }
