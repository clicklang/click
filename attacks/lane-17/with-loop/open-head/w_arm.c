void take(int *p);
int f(int *p, int n) { int i = 0; if (n) { while (i < 3) { i = i + 1; take(p); } } return 0; }
