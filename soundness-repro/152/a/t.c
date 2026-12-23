struct ops { int (*fn)(int); };
static int id(int a) { return a; }
int f(void) { long x = 0; struct ops *p = (struct ops *)(void *)&x; p->fn = id; return p->fn(3); }
