int f(int *p, int a, int b, int x) { if (x > 0) { x = 1; } else { x = 2; } return a <= b; }
int run(void) { int m[4] = {0, 0, 0, 0}; return f(m, 3, 1, 0); }
