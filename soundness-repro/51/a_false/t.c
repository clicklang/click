int f(unsigned char *p) { return 0; }
int g(void) { unsigned char c = 0; return f(&c); }
