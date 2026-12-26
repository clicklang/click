#include <stdlib.h>
#include <string.h>
void sink(unsigned char *o);
void f(unsigned char *s) { unsigned char *o = malloc(8); if (o == 0) { return; } memcpy(o, s, 8); sink(o); free(o); }
