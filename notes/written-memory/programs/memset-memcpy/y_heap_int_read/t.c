#include <stdlib.h>
#include <string.h>
int f(unsigned char *s) { int *o = malloc(4); if (o == 0) { return 0; } memcpy(o, s, 4); int r = *o; free(o); return 0; }
