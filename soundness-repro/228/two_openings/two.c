void set(unsigned long *n, unsigned long w, int *q) { n[0] = 8; n[1] = (unsigned long)q; }
void start(unsigned long *n, unsigned long w, int *p) { n[0] = 0; n[1] = (unsigned long)p; }
int g(unsigned long *n, unsigned long w, int *q) { unsigned long a; unsigned long b; a = n[1]; set(n, w, q); b = n[1]; if (a == b) return 5; return 7; }
int run(void) { int x[4]; unsigned long n[2]; int r; x[0] = 0; x[1] = 0; x[2] = 0; x[3] = 0; n[0] = 0; n[1] = 0; start(n, (unsigned long)(x + 2), x + 2); r = g(n, (unsigned long)(x + 2), x); return r; }
