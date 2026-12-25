int h(int *p) { return *p; } int g(int *q) { if (!q) return 1; return h(q); }
