#include <string.h>
int f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); return *(int *)(void *)o; }
