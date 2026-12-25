int get0v(int *q) { return *q; }
void up01c(int *q, int *z1) { }
int get1o(int *q, int *z1) { return *q; }
int run(int *q, int *z1, int *z2, int g) { *z1 = 0; *z2 = 0; *q = 42; get0v(q); up01c(q, z1); int r = get1o(q, z1); return r; }
