#include <string.h>
int f(void) { int x[1]; int y; x[0] = 1; int i = 0; while (i < 2) { memcpy(x, &y, 4); i = i + 1; } return (x[0] == 0) + (x[0] != 0); }
