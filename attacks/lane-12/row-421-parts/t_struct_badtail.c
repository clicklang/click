struct s { int v; int w; };
void drop(struct s *p);
void f(int *r, struct s *q) { drop(q); }
