struct ops { int (*fn)(int); };
static int id(int a) { return a; }
int f(void) { struct ops o; struct ops *p = &o; p->fn = id; return p->fn(3); }
