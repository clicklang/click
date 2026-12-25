void h(int *p) { }
int g(int *q) { if (!q) return 1; h(q); return 0; }
