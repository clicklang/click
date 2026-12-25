void up01vf(int *q) { }
void up12cf(int *q, int *z2) { }
int get0v(int *q) { return *q; }
int run(int *q, int *z2) { *z2 = 0; *q = 42; up01vf(q); up12cf(q, z2); return get0v(q); }
