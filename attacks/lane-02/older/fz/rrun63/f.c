int get0o(int *q) { return *q; }
void up02c(int *q, int *z1) { }
int get2o(int *q, int *z1) { return *q; }
int run(int *q, int *z1) { *z1 = 0; *q = 42; get0o(q); up02c(q, z1); return get2o(q, z1); }
