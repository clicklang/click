struct s { int x; };
void f(int k, int c) { struct s a[2]; struct s v; struct s w; struct s *p = a; v.x = 1; w.x = 2; *(p + k) = c ? v : w; }
