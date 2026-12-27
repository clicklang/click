struct s { int *d; };
void take(int *p); void swallow(struct s *h, int *p);
int f(struct s *h, int *p, int *a, int n) { swallow(h, p); return 0; }
