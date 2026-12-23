#include <stdlib.h>
int32 f(int32* x) { int32* p = malloc(4); if (p == 0) { return 0; } *p = 1; return 0; }
