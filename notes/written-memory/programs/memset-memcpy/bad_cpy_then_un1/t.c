#include <string.h>
void un(unsigned char *q);
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 8); un(o + 3); }
