void trash(int *p, int k);
int g(int *q, int k, int n) { int r; int i; i = 0; while (i < n) { if (k > 0) { r = *q; } trash(q, k); i = i + 1; } return 0; }
