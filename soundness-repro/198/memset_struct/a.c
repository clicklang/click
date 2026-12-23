struct t { int a; int b[2000]; };
static void *memset(void *a, int c, unsigned long n) { return a; }
int g(void) { struct t x; int i = 0; x.a = 5; x.b[7] = 6; x.b[1999] = 6; return x.b[7]; }
int h(void) { struct t x = {0}; return x.b[7] + x.a; }
int f(void) { memset(0, 0, 0); g(); return h(); }
