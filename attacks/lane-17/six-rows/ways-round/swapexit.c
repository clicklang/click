struct s { int *d; int n; };
void swp(struct s *p, struct s *q);
void f(struct s *p, struct s *q, int *a, int *b) { swp(p, q); }
