struct s { int *a; };
int g(struct s *q) { if (!q) return 0; int *t = q->a; return t == 0; }
