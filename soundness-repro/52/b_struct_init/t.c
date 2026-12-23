struct s { int a; int b; };
int f(void) { int x = 1; struct s v = { x++, x }; return v.b; }
