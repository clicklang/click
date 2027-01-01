int f(int *b, int n) { int *p = b; int *e = b + n; int i = 0; int c = 0; while (i < n) { if (p == e) return 0; i = i + 1; } return p == e; }
