void g(int *n, int *d) { *n = 1; } void f(int *n, int *d, int *slot) { g(n, d); *n = 2; }
