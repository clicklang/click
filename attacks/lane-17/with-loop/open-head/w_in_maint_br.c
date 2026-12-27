void take(int *p);
int f(int *p, int n) { int j = 0; int i = 0; while (j < 1) { j = j + 1; i = 0; if (n) { while (i < 3) { i = i + 1; take(p); } } } return 0; }
