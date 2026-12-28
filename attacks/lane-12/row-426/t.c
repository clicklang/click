int g(int *p, int n, int m) { int i = 0; while (i < n) { if (i == 5) { *p = 0; return 0; } i = i + 1; } *p = 1; return 1; }
