void g(unsigned char *p);
int f(unsigned char *p) { g(p); int r = p[1]; return r; }
