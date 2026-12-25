int h(int *p, int n) { return p[0]; }
int g(int *q, int n) { if (n <= 0) return 1; return h(q, n); }
