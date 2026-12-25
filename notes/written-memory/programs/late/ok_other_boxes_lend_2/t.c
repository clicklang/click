int h(int *p) { return *p; }
int g(int *q, int *z) { if (!z) return 0; return h(z); }
