#include <stdlib.h>
int32* impl(int32* h) { int32* p = malloc(4); if (p != 0) { *p = 1; } return p; }
int32 use(int32* (*mk)(int32*), int32* h) { int32* q = mk(h); int32 r = *q; free(q); return r; }
int32 top(int32* h) { return use(impl, h); }
