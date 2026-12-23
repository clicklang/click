#include <stddef.h>
int peek(int *flag) { int v; v = *flag; return 0; }
int boom(void) { int r; r = peek(NULL); return r; }
