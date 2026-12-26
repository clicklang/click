#include <stdlib.h>
#include <string.h>
int f(void) { int *o = malloc(4); if (o == 0) { return 0; } memset(o, 0, 4); int r = *o; free(o); return 0; }
