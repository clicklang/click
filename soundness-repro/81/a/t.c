int gx; static int bump(int a) { return a; }
int f(void) { int x = 1; gx = 0; return (gx + x) + bump(x = 5); }
