int both(int *p, int *q) { int a = *p; *q = a + 1; return *p; }
int use(int *p) { int r = both(p, p); return r; }
