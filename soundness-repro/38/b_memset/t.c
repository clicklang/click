#include <string.h>
int f(unsigned char *p, unsigned long n) {
    memset(p, 0, n);
    if (p == 0) return 1;
    return 2;
}
