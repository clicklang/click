void h(unsigned char *p);
void f(unsigned char *p, int n) { int j;  j = 0; while (j < 3) { h(p); p[0] = 1; j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; a[0] = 1; a[1] = 2; a[2] = 3; f(a, 3); return a[0]; }
