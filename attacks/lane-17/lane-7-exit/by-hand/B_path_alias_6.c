struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int *x, int c) { if (c == 1) { p->n = 3; } }
