int isset(int *p) { if (p) return 1; return 0; }
int g(int *q) { int s = isset(q); if (s == 0) return 0; int r = *q; return r; }
