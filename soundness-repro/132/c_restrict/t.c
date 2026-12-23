int f(int *restrict a, int *restrict b) { *a = 1; *b = 2; return *a; }
int g(void) { int x = 0; return f(&x, &x); }
