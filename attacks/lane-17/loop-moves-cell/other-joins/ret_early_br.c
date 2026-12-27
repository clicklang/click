struct s { int *d; };
void swallow(struct s *h, int *p); void take(int *p); int test(struct s *h, int *p);
int f(struct s *h, int *p, struct s *k, int n) { if (n) { swallow(h, p); return 1; } return 0; }
