void g(unsigned char *q) { q[1] = 7; }
int f(unsigned char *p) { p[0] = 3; g(p - 1); return p[0]; }
