struct s { int *d; int n; };
void f(struct s **h, struct s *p, struct s *q, int *a, int *b, int *a1) { *h = q; p->n = 0; p->n = 3; }
