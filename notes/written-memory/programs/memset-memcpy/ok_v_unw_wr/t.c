#include <string.h>
void wr(unsigned char *q, unsigned char *s);
void br(unsigned char *q, unsigned char *s);
void unw(unsigned char *q, unsigned char *s);
void rb(unsigned char *q, unsigned char *s);
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 8); unw(o + 4, s + 4); wr(o + 4, s + 4); }
