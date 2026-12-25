int *mk(int n);
int g(int n) { int *q; int r; q = mk(n); if (!q) return 0; r = *q; return r; }
