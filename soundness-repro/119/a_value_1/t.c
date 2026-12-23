struct s { int x; };
int f(int c) { const int k = 1; struct s v; struct s w; struct s *p = (struct s *)(void *)&k; v.x = 2; w.x = 2; *p = c ? v : w; return k; }
