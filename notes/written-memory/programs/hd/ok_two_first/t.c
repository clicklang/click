void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { int i; int j; i = 0; while (i < n) { p[i] = 7; i = i + 1; } j = 0; while (j < 3) { if (c) { h(p); p[0] = 1; } else { g(p); } j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; f(a, 3, 1); return a[0]; }
