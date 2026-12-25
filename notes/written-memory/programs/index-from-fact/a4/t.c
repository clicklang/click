void h(int *q);
void f(int *p, int n, int i, int j) { h(p + i); p[j] = 1; }
