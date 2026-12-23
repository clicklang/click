#include <stdlib.h>
int32* mk() { int32* p = malloc(4); return p; }
int32 f() { int32* p = mk(); if (p == 0) { return 0; } int32 r = *p; free(p); return r; }
