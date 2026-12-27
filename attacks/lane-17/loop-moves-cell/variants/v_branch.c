struct s { int *d; };
void take(int *p); void eatcell(struct s *h, int *p); void eatcellraw(struct s *h, int *p); void eat_other(struct s *h, int *p); void eat_abs(struct s *h, int *p); void swallow(struct s *h, int *p);
int f(struct s *h, int *p, int *a, int n) { if (n) { swallow(h, p); } return 0; }
