void h(unsigned char *p);
void f(unsigned char *p, int i, int n) { p[i] = 1; h(p + i); p[i] = 2; }
unsigned char top(void) { unsigned char a[2]; f(a, 0, 2); return a[0]; }
