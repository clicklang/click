void trash(int *p, int k);
int g(int *q, int k) { int r; if (k <= 0) return 0; *q = 1; trash(q, k); r = *q; return r; }
