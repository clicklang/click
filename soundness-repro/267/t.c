#include <stdlib.h>
void h(int x);
int run(int n) { int* q = malloc(sizeof(int)); if (q == 0) return 0; *q = 1; h(n); free(q); return 0; }
