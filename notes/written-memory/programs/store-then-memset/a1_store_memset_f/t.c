#include <string.h>
void f(unsigned char *o, const unsigned char *s) { o[0] = 1; memset(o + 1, 0, 7); }
