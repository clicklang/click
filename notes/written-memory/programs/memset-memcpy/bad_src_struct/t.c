#include <string.h>
struct rc { char c; int x; };
void f(unsigned char *o, struct rc *s) { memcpy(o, s, 8); }
