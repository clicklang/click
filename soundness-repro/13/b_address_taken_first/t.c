static int bump(int *p) { if (p) { *p = 7; } return 0; }
int f(void) { int x = 1; int *p = &x; int r = 0; r = x + bump(p); return r; }
