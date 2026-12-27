int rd(const int *q);
int mix(int *w, const int *q);
int f(int *p, int c, int i) { p[2] = 1; return rd(p + 2); }
int g(int *p, int c, int i) { p[2] = 1; return rd(p + i); }
int h(int *p, int c, int i) { p[2] = 1; return mix(p + i, p + 2); }
