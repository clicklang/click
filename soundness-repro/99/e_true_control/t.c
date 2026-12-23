struct s { int x; int y; };
void f(struct s *p) { p->x = 1; p->x = 2; }
