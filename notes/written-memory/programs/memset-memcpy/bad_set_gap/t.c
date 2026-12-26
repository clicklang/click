#include <string.h>
void f(unsigned char *o, unsigned char *s) { memset(o, 0, 3); memcpy(o + 4, s, 4); }
