struct s { int *d; };
void swallow(struct s *h, int *p);
int f(struct s *h, int *p, int *q, int n) { swallow(h, p); return 0; }
