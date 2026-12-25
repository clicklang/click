struct s { int a; int b; };
int f(struct s *p, struct s *z) { p->a = 1; return z->b; }
