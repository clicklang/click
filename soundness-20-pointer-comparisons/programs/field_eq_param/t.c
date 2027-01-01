struct s { int *p; };
int f(struct s *s, int *q) { return s->p == q; }
