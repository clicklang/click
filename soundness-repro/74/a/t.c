int f(void) { int *p[2]; for (int i = 0; i < 2; i++) { int x = 0; p[i] = &x; } return p[0] == p[1]; }
