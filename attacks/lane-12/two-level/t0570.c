struct s { int *d; int n; };
void f(struct s **h, struct s *p, struct s *q, int *a, int *b, int *a1) { p->n = 1; p->n = 0; p->d = a1; }
