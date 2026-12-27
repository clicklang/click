struct s { int *d; int n; };
struct w { int a; int b; long c; };
void swallow(struct s *h, int *p); void conv(struct s *h, int *p); void wrap(struct s *h, int *p); void open_(struct s *h, int *p);
void sw_all(struct s *h, int *p, int n); void swk(struct s *h, struct s *k); void swo(struct s *h, int *p); void swr(struct s *h, int *p); void unswo(struct s *h, int *p);
void re(int *q); void grow(struct s *h, int *b); void grow2(struct s *h, int *b); void swallowc(struct s *h, int *p);
void keep(struct s *h, int *p);
int f(struct s *h, struct s *k, int *p, int *q, int n) { int i = 0; while (i < 2) { i = i + 1; if (n) { swallow(h, p); return 1; } } return 0; }
