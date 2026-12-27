struct s { int *d; };
void swallow(struct s *h, int *p); void take(int *p); int test(struct s *h, int *p);
int f(struct s *h, int *p, struct s *k, int n) { int r = 0; if (n) { swallow(h, p); } else { swallow(h, p); } r = 2; return r; }
