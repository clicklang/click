#include <stdlib.h>
void drop(int *p) { free(p); }
void spin(int *p) { while (1) { } }
void set(int *p) { *p = 5; }
int f(int *s) { int a; set(s); a = *s; return a; }
