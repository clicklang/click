#include <stdint.h>
int f(unsigned char *d, unsigned char *s, int n) { uintptr_t a = (uintptr_t)d; uintptr_t b = (uintptr_t)s; return a < b; }
