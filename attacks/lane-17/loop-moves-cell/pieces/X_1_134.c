struct s { int *d; int n; };
void swallow(struct s *h, int *p); void reset(struct s *h, int *p); void wrap(int *p); void wrap2(int *p); void unwrap(int *p);
void unwrap2(int *p); void mkbox(int *p); void use(int *p, int a, int b); void part(int *p, int n); void take(int *p);
int f(struct s *h, int *p, int *q, int n) { int i = 0; while (i < 2) { i = i + 1; swallow(h, p + 3); use(p, 2, 3); wrap2(p + 1); } return 0; }
