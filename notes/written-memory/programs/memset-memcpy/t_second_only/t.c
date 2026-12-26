#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o + 4, s, 4); memset(o, 0, 4); }
