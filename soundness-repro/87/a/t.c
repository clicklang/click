void add(int* c) { int i; i = 0; while (i < 3) { c[0] = c[0] + 1; i = i + 1; } }
int life(void) { int x; x = 0; add(&x); return x; }
