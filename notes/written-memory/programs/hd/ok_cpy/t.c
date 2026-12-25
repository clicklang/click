#include <string.h>
void init(int *p);
int f(int k) { int x[2]; int y[2]; int u[2]; int j; int r; r = 0; init(x); u[0] = 1; u[1] = 2; j = 0; while (j < 3) { r = x[k]; memcpy(x, u, 8); j = j + 1; } return r; }
