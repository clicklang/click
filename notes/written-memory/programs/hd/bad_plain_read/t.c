void h(unsigned char *p);
void f(unsigned char *p, int n) { int j; int r; r = 0; j = 0; while (j < 3) { r = p[0]; h(p); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; a[0] = 1; a[1] = 2; a[2] = 3; f(a, 3); return a[0]; }
