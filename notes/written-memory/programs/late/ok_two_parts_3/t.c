int h(int *p) { return p[0]; }
int g(int *q) { if (!q) return 1; return h(q); }
