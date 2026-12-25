void g(int *n, int *d, int *slot) { *n = 2; }
void f(int *n, int *d, int *slot) { g(n, d, slot); }
