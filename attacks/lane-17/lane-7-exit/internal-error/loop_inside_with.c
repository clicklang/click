struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int k) { int i = 0; while (i < 2) { p->n = p->n + 1; i = i + 1; } }
