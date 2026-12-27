struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int *k) { p->n = 3; *k = 4; }
