int f(void) { int *p[2]; int x = 0; int y = 0; p[0] = &x; p[1] = &y; return p[0] == p[1]; }
