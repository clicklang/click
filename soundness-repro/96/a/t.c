int rd(int *p, int *q) { return *q; }
int f(int *p, int *q) { *q = 1; return rd(p, q); }
