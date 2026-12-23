void init(unsigned long *n, int *q, unsigned long w) { n[0] = 8; }
int f(unsigned long *n, int *q, unsigned long w) { if ((unsigned long)q + n[0] == w) return 5; return 7; }
int run(void) { int x[4]; x[0] = 0; x[1] = 0; x[2] = 0; x[3] = 0; unsigned long n[1]; n[0] = 0; init(n, x, (unsigned long)(x + 2)); return f(n, x + 2, (unsigned long)(x + 2)); }
