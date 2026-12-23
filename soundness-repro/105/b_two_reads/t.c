#include <string.h>
int f(void) { int x = 1; int y; memcpy(&x, &y, sizeof(int)); int a = x; int b = x; return a == b; }
