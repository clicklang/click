struct s { int *d; };
void swallow(struct s *h, int *p); void take(int *p); int test(struct s *h, int *p);
int f(struct s *h, int *p, struct s *k, int n) { int r = 0; switch (n) { case 0: swallow(h, p); break; case 1: r = 1; break; default: break; } return r; }
