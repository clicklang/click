static int same(int *p, int *q) { return ((unsigned long)p == (unsigned long)q) == (p == q); }
int g(void) { int x = 1; int y = 2; return same(&x + 1, &y); }
