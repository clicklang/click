struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int i, int n) { if (i != 0) { p->d = b; } }
