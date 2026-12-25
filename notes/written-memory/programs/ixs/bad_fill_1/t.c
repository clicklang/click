void h(unsigned char *p);
void g(unsigned char *p);
void f(unsigned char *p, int n, int j) { int i; i = 0; while (i < n) { p[i] = 7; i = i + 1; } h(p + 1); }
