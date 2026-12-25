struct s { int a; int b; };
int g(struct s *q) { if (!q) return 0; struct s t = *q; return t.a; }
