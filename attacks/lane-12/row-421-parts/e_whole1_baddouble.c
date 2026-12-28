struct s { int v; int w; };
void drop(struct s *p);
void f(struct s *p, struct s *q) { drop(q); drop(q); }
