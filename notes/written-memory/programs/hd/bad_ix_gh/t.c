void h(unsigned char *p);
void g(unsigned char *p);
void f(unsigned char *p, int n, int c) { int j; j = 0; while (j < n) { g(p); h(p + 1); g(p + 2); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; a[0]=1; a[1]=1; a[2]=1; f(a, 3, 1); return a[0]; }
