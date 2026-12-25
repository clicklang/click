void up01c(int *q, int *z1, int g) { }
int get1o(int *q, int *z1, int g) { return *q; }
void up12vf(int *q, int *z1, int *z2, int g) { }
int get2v(int *q, int *z1, int *z2, int g) { return *q; }
void end2(int *q, int *z1, int *z2, int g) { }
int get1c(int *q, int *z1, int g) { return *q; }
int run(int *q, int *z1, int *z2, int g) { *z1 = 0; *z2 = 0; *q = 42; up01c(q, z1, g); get1o(q, z1, g); up12vf(q, z1, z2, g); get2v(q, z1, z2, g); end2(q, z1, z2, g); int r = get1c(q, z1, g); return r; }
