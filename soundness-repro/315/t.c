unsigned char *mk(void) { return (unsigned char *)"ab"; }
int run(void) { unsigned char *p = mk(); p[0] = 7; return p[0]; }
