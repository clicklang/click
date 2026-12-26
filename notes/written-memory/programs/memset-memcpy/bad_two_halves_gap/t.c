#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); memcpy(o + 5, s + 5, 3); }
