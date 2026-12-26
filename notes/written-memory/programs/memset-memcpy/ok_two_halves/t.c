#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); memcpy(o + 4, s + 4, 4); }
