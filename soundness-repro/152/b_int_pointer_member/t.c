struct ops { int *fn; };
int f(void) { long x = 0; int y = 3; struct ops *p = (struct ops *)(void *)&x; p->fn = &y; return *p->fn; }
