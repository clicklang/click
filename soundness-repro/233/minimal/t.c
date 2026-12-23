void put(int *p, int v) { *p = v; }
static void h(int *p) { put(p, 8); }
int f(void) { int z = 3; h(&z); return z; }
