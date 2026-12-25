void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n) { int i; int j; int r; i = 0; while (i < n) { p[i] = 7; i = i + 1; } r = 0; j = 0; while (j < 3) { g(p); h(p + 1); p[1] = 1; g(p + 2); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
