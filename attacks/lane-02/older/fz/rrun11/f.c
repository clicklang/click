void up01vf(int *q, int *z1) { }
void up03cf(int *q, int *z1, int *z2, int g) { }
int get3o(int *q, int *z1, int *z2, int g) { return *q; }
int run(int *q, int *z1, int *z2, int g) { *z1 = 0; *z2 = 0; *q = 42; up01vf(q, z1); up03cf(q, z1, z2, g); int r = get3o(q, z1, z2, g); return r; }
