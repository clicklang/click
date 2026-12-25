void h(unsigned char *p);
void f(unsigned char *p, int n) { p[0] = 5; h(p); p[0] = 1; }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
