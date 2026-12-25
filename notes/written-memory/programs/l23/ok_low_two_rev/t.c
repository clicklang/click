void h(unsigned char *p);
void f(unsigned char *p, int n) { int i; i = 0; while (i < n) { p[i] = 7; i = i + 1; } h(p + 1); h(p); p[1] = 1; p[0] = 1;  }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
