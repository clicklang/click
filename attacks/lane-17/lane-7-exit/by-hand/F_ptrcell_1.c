struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int **k, int *b) { p->n = 3; *k = a + 2; }
