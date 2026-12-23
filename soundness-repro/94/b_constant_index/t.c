#include <stdlib.h>
int32 f(int32 i) { int32* p = calloc(4, 4); if (p == 0) { return 0; } int32* q = realloc(p, 32); if (q == 0) { free(p); return 0; } int32 r = q[5]; free(q); return r; }
