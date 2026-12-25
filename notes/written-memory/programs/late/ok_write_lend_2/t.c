int h(int *p) { return *p; }
int g(int *q) { if (!q) return 0; *q = 4; return h(q); }
