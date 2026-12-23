#include <stdint.h>
void g(int32_t* n, int32_t* d) { d[1] = 9; *n = 1; }
int32_t f(int32_t* n, int32_t* d) { *n = 2; d[1] = 2; g(n, d); return 7; }
