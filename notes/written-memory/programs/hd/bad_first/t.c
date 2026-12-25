void h(unsigned char *p);
void f(unsigned char *p, int n) { int j; p[0] = 1; j = 0; while (j < 3) { h(p); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
