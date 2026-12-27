struct s { int *d; };
void swallow(struct s *h, int *p); void take(int *p); int test(struct s *h, int *p);
int f(struct s *h, int *p, struct s *k, int n) { int i = 0; while (i < 2) { i = i + 1; swallow(h, p); swallow(k, p); } return 0; }
