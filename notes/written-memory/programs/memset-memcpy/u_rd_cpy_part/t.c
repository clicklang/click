#include <string.h>
void rd(unsigned char *q);
void rdn(unsigned char *q);
void f(unsigned char *o, unsigned char *s) { rd(s); memcpy(o, s, 4); memset(o + 4, 0, 4); }
