struct s { int *d; int n; };
struct two { int a[4]; int b[4]; };
struct mix { struct s x; struct s y; int t[2]; };
void take(struct s *p); void taker(struct s *p); void mv(struct s **h); void adj(int *a, int *b); void same(struct s *p, struct s *q); void samei(int *a, int *b);
void takei(int *p);
int f(struct s **h, struct s **k, struct s *p, struct s *q, int *a, int *b, struct two *w, struct mix *m, int i) { int *e = (int *)w; int *x = w->a; if (e == x) { x[5] = 1; } return 0; }
