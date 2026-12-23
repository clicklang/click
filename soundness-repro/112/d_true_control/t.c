struct s { int x; };
struct s g(void) { struct s r; r.x = 1; return r; }
int f(int k) { struct s a[2]; struct s *p = a; *(p + k) = g(); if (k == 5) { return 0; } return 1; }
