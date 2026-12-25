#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o) { struct rc s; s.c = 1; s.x = 2; memcpy(o, &s, 8); }
