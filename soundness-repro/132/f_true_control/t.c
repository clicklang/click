int f(int *a, int *b) { *a = 1; *b = 2; return *a; }
int g(void) { int x = 0; return f(&x, &x); }
int h(int *p) { if (p == 0) return 1; return 2; }
int k(void) { return h(0); }
