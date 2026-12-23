#include <string.h>
int f(void) { int x = 1; int y; memcpy(&x, &y, sizeof(int)); return (x == 0) + (x != 0); }
