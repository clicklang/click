void h(unsigned char *p);
void g(unsigned char *p);
void init(unsigned char *p, int n);
void f(unsigned char *p, int n, int j) { init(p, n); h(p + 1); }
