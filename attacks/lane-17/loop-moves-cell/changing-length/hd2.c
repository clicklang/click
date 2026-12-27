struct s { int *d; int n; };
void tk(int *p, int n); void tk1(int *p); void put(struct s *h, int *p, int n); void keep(int *p, int n);
int f(struct s *h, int *p, int n) { int i = 0; while (i < 2) { i = i + 1; tk1(h->d); h->d = p; } *p = 1; h->d[0] = 2; return 0; }
