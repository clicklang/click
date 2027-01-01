int f(int *b, int n, int *q) { int i = 0; int r = 0; while (i < n) { if (b + i == q) r = 1; i = i + 1; } return r; }
