struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int i, int n) { int *r = b; if (i != 0) { r = a + 2; } p->n = 3; }
