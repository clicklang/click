void h(unsigned char *p);
void g(unsigned char *p);
void f(unsigned char *p, int n, int j) { g(&p[1]); }
