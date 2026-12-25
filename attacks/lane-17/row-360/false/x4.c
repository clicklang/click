#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s, int *q) { int a; drop(s); a = *s; spin(s); return a; }
