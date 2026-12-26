#include <string.h>
struct rc { char c; int x; };
void f(int *o, int *s) { struct rc a; a.c = 1; a.x = 2; memcpy(o, &a, 8); }
