#include <stdlib.h>
void g(int *q) { }
int f(int *q) { free(q); g(0); return 0; }
