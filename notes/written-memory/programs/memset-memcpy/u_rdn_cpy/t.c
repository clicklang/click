#include <string.h>
void rd(unsigned char *q);
void rdn(unsigned char *q);
void f(unsigned char *o, unsigned char *s) { rdn(s); memcpy(o, s, 8); }
