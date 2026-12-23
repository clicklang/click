int f(void) { double a[2] = {0.0, 0.0}; double *p = a; return 1.0 / -*(p + 1) < 0.0; }
