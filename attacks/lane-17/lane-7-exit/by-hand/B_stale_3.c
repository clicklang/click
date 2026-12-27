struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int i, int n) { p->d = b; p->n = 2; p->d = a; }
