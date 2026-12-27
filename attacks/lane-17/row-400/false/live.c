#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
int f(int *s) { int a = 0; drop(s); a = s == 0; spin(s); return a; }
