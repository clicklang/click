int rd(int *p, int *q) { return *q; }
int use(int *p, int *q) { *p = 0; *q = 0; *q = 7; return rd(p, q); }
