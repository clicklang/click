#include <stdlib.h>
void may(int32* x);
int32 f(int32* x) { int32* p = malloc(4); may(x); if (p != 0) { free(p); } return 0; }
