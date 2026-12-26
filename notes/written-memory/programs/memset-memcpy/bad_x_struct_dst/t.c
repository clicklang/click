#include <string.h>
struct rc { char c; int x; };
void f(struct rc *d, unsigned char *s) { memcpy(d, s, 4); }
