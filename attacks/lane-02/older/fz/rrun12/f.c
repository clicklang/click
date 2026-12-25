void up02c(int *q, int *z2) { }
int get2c(int *q, int *z2) { return *q; }
int get2v(int *q, int *z2) { return *q; }
int run(int *q, int *z2) { *z2 = 0; *q = 42; *q = 7; *q = 7; up02c(q, z2); get2c(q, z2); int r = get2v(q, z2); return r; }
