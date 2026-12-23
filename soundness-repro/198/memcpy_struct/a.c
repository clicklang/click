struct t { long a[2000]; };
static void *memcpy(void *a, const void *b, unsigned long n) { return a; }
struct t x, y;
int f(void) { x.a[0] = 1; y.a[0] = 2; memcpy(0, 0, 0); x = y; return x.a[0]; }
