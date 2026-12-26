#include <stdlib.h>
#include <string.h>
unsigned char *f(unsigned char *s) { unsigned char *o = malloc(8); if (o == 0) { return 0; } memcpy(o, s, 8); free(o); return 0; }
