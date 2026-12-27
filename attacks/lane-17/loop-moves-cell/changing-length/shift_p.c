struct s { int *d; int n; };
void tk(int *p, int n); void tk1(int *p); void put(struct s *h, int *p, int n); void keep(int *p, int n);
int f(struct s *h, int *p, int n) { int i = 0; while (i < 2) { i = i + 1; tk1(p); p = p + 1; n = n - 1; }  return 0; }
