struct s { int v; int w; };
void drop(struct s *p);
int f(struct s *p, struct s *q) { drop(q); return q->v; }
