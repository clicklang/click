struct s { int a[4]; int b[4]; };
int g(int *d, int *occ) { d[5] = 7; return d[5]; }
int f(struct s *p, int *occ) { int z = 0; return g(p->a, occ); }
