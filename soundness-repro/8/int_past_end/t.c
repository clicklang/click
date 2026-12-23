int f(void) { int x[2]; int y[2]; x[0] = 1; y[0] = 1;
  int d = (unsigned long)(x + 2) == (unsigned long)y; int e = (unsigned long)(y + 2) == (unsigned long)x; return d + e; }
