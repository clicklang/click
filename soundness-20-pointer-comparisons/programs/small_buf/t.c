struct s { int *d; int in[4]; };
int f(struct s *s) { return s->d == s->in; }
