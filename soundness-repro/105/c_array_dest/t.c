#include <string.h>
int f(void) { int x[1]; int y; x[0] = 1; memcpy(x, &y, sizeof(int)); return (x[0] == 0) + (x[0] != 0); }
