struct s { int *d; int n; };
void f(struct s **h, struct s *p, struct s *q, int *a, int *b, int *a1) { p->d[0] = 5; p->d[0] = 5; p->n = 3; }
