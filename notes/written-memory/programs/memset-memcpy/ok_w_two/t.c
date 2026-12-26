#include <string.h>
void f(int *o, int *s) { memcpy(o, s, 4); memcpy(o + 1, s + 1, 4); }
