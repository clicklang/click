#include <stdlib.h>
int32* make() { int32* z = malloc(4); if (z == 0) { return 0; } int32* p = malloc(4); free(z); return p; }
