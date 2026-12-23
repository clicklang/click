struct s { int x; int y; };
struct s *sames(struct s *p) { return p; }
int f(void) { struct s v; struct s u; struct s *q = sames(&v); u = *q; int k = 0; if (u.x > 0) k = 1; if (u.x <= 0) k = k + 1; return k; }
