struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, struct t *t) { p->d = &t->b; p->n = 1; }
