int *make(int n);
void drop(int *p);
int f(void) { int *p = make(1); int a = *p; unsigned long x = (unsigned long)p; drop(p); int *q = make(2); int b = *q; int r = 0; if (x == (unsigned long)q) { r = a != b; } drop(q); return r; }
