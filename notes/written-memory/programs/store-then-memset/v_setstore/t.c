#include <string.h>
void f(unsigned char *o, unsigned long n) { memset(o, 0, n); o[n] = 1; }
