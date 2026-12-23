__attribute__((nonnull)) int f(int *p) { if (p == 0) return 1; return 2; }
int g(void) { return f(0); }
