struct s { int *d; int n; };
struct t { int a; int b; int c; };
int *f(struct s *p, int *a, int *b, int i, int n) { p->n = 3; if (i) { return a + 2; } return b; }
