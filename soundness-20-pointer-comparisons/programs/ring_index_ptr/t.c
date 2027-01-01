int *f(int *b, int i) { int *p = b + i; p = p + 1; if (p == b + 8) p = b; return p; }
