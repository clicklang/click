#include <string.h>
int f(unsigned char *p, const unsigned char *q, unsigned long n) {
    memcpy(p, q, n);
    return 1;
}
