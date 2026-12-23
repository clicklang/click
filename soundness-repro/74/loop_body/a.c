void g(int *p);
int f3(void) { int *p = 0; int *r = 0; for (int i = 0; i < 2; i++) { int x = 5; g(&x); r = &x; if (i == 1) { return p == r ? 4 : 5; } p = &x; } return 5; }
