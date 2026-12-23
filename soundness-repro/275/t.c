struct s { int a; int b; };
int f(void) { struct s t[3]; struct s *q = 0; struct s *p = t; return (long)(p - q) == (long)p; }
