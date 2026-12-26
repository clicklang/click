#include <string.h>
void f(unsigned char *o, unsigned long n) { o[0] = 1; memset(o + 1, 0, n); }
