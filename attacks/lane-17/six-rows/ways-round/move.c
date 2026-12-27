struct s { int *d; int n; };
void f(struct s *p, int *b, int *x) { p->d = b; }
