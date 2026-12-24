int f(int *c) { int r = c[-2]; int k = 0; if (r < 128) { k = k + 1; } if (r >= 128) { k = k + 1; } return k; }
int g(void) { int d[4]; return f(d + 2); }
