struct s { int x; };
int f(int k) { struct s a[2]; struct s v; struct s *p = a; v.x = 1; *(p + k) = v; if (k == 5) { return 0; } return 1; }
