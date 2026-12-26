struct s { int k; int *d; struct s *next; int *e; unsigned long w; };
void ec(int *x); void gc(int *x); void es(struct s *h); void gs(struct s *h); void ew(unsigned long w); void eb(void); void en(int *x, int n); void eo(int **a);
int f0(int *x) { int c = 0; ec(x); c = x == 0; return c; }
int f1(int *x, int *y) { int c = 0; ec(x); c = y == 0; return c; }
int f2(struct s *h, int *y) { int c = 0; es(h); c = y == 0; return c; }
int f3(struct s *h) { int c = 0; int *y = h->d; es(h); c = y == 0; return c; }
int f4(int *x, unsigned long w) { int c = 0; ew(w); c = x == 0; return c; }
int f5(int *x) { int c = 0; eb(); c = x == 0; return c; }
int f6(int *x, int n) { int c = 0; while (n > 0) { ec(x); gc(x); n = n - 1; } c = x == 0; return c; }
int f7(int *x, int n) { int c = 0; if (n > 0) { ec(x); } else { ec(x); } c = x == 0; return c; }
int f8(int *x) { int c = 0; int *z = x; ec(x); c = z == 0; return c; }
int f9(struct s *h, int *y) { int c = 0; h->e = y; es(h); c = h->e == 0; return c; }
int f10(int **a, int *y) { int c = 0; eo(a); c = y == 0; return c; }
int f11(int *x) { int c = 0; int *z = x + 1; ec(x); c = z == 0; return c; }
