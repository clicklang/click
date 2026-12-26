#include <string.h>
void un(unsigned char *q);
void f(unsigned char *o, unsigned char *s) { int j; j = 0; while (j < 3) { memcpy(o, s, 8); un(o); j = j + 1; } }
