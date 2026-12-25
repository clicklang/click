void trash(int *p, int k);
int g(int *q, int k) { int r; if (k > 0) { *q = 1; } if (k > 0) { trash(q, k); } if (k > 0) { r = *q; return r; } return 0; }
