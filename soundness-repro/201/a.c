int g(int a) { return a + 1; }
int f(int m, int *p) { *p = 4; if (m == 4 && g(m) == 5) { *p = 1; } return 0; }
