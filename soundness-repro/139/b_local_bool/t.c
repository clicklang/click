#include <string.h>
int g(void) { _Bool b; unsigned char c[1]; c[0] = 255; b = 0; memcpy(&b, c, 1); return b; }
