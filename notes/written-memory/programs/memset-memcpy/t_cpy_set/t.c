#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); memset(o + 4, 0, 4); }
