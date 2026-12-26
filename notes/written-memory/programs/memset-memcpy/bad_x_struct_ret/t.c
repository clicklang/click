#include <string.h>
struct rc { char c; int x; };
void f(unsigned char *o, struct rc *s) { struct rc a; a = *s; memcpy(o, &a, 8); }
