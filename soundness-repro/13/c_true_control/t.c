static int bump(int *p) { if (p) { *p = 7; } return 0; }
int f(void) { int x = 1; int *p = 0; int r = 0; int i = 0; while (i < 2) { { int b = bump(p); r = x + b; } p = &x; i++; } return r; }
