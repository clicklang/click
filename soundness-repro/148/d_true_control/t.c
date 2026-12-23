#include <stdlib.h>
void may(int32* x);
int32 f(int32* x) { int32* p = malloc(4); if (p == 0) { return 0; } *p = 1; free(p); may(x); return 0; }
