struct s { int x; };
const struct s k = {1};
void f(void) { struct s v; struct s *p = (struct s *)&k; v.x = 2; *p = v; }
