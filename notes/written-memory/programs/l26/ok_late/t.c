int h(int *p) { return *p; } int f(int *x) { *x = 4; return h(x); }
