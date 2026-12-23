static int x = 1; static int g(void) { x = 2; return 0; }
int f(void) { x = 1; int v[2] = { x, g() }; return v[0]; }
