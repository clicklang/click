struct s { int k; int *d; struct s *next; int *e; unsigned long w; };
void up(int *x); void uh(struct s *h); void uw(unsigned long w); void ub(void); void u2(int *x);
int g0(int *x) { int a = *x; up(x); return a == *x; }
int g1(int *x, int *y) { int a = *y; up(x); return a == *y; }
int g2(struct s *h) { int a = *h->d; uh(h); return a == *h->d; }
int g3(struct s *h, int *y) { int a = *y; uh(h); return a == *y; }
int g4(int *x, unsigned long w) { int a = *x; uw(w); return a == *x; }
int g5(int *x, int n) { int a = *x; while (n > 0) { up(x); n = n - 1; } return a == *x; }
int g6(int *x, int n) { int a = *x; if (n > 0) { up(x); } else { up(x); } return a == *x; }
int g7(int *x, int n) { int a = *x; while (n > 0) { *x = n; n = n - 1; } return a == *x; }
int g8(int *x) { int a = *x; ub(); return a == *x; }
int z1(int *x) { int c = 0; int *z = x + 1; up(x); c = z == 0; return c; }
