int f(void) { int m[4]; int *a = m + 3; int *b = m + 1; long g = a - b; return g == 2; }
