int store(int *p, int *q) { *q = 1; return *p; }
int use(int *p) { int r = store(p, p); return r; }
