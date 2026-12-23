struct s { int x; int y; };
int g(int *p) { return *p; }
int f(void) { struct s v; struct s z; v.x = 1; v.y = 2; z.x = 3; z.y = 4; g(&v.x); v = z; return v.y; }
