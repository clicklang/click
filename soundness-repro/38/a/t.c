#include <string.h>
int f(unsigned char *p, const unsigned char *q, unsigned long n) {
    memcpy(p, q, n);
    if (p == 0) return 1;
    return 2;
}
