struct s { int *d; int n; };
struct two { int a[4]; int b[4]; };
struct mix { struct s x; struct s y; int t[2]; };
void take(struct s *p); void taker(struct s *p); void mv(struct s **h); void adj(int *a, int *b); void same(struct s *p, struct s *q); void samei(int *a, int *b);
int f(struct s **h, struct s **k, struct s *p, struct s *q, int *a, int *b, struct two *w, struct mix *m, int i) { int *e = a; if (a == b) { return 0; } e = e + 4; if (e == b) { e[0] = 2; return b[0]; } return 2; }
