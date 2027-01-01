struct s { int *p; int *q; };
int f(struct s *s) { if (s->q == 0) return 0; return s->p == s->q; }
