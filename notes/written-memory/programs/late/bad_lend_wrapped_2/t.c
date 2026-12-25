int h(int *p) { if (p) return *p; return 0; }
int g(int *q) { return h(q); }
