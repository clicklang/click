#include <stdint.h>
int f(unsigned char *d, unsigned char *s) { return (uintptr_t)d < (uintptr_t)s; }
