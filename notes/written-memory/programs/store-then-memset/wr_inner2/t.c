#include <string.h>
void f(unsigned char *o, const unsigned char *s) { memset(o, 0, 3); o[3] = 1; o[4] = 1; memset(o + 5, 0, 3); }
