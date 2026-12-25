int h(int *p) { return *p; } int f(int *x, int c) { if (c) { *x = 1; } else { *x = 2; } return h(x); }
