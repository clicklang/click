void trash(int *p, int k);
int g(int *q, int k, int n) { int r; int i; if (k > 0) { *q = 1; } i = 0; while (i < n) { trash(q, k); i = i + 1; } if (k > 0) { r = *q; return r; } return 0; }
