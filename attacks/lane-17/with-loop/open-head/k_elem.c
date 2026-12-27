void take(int *p);
int f(int *p, int *q, int n) { int i = 0; while (i < 3) { i = i + 1; take(p + 1); } return 0; }
