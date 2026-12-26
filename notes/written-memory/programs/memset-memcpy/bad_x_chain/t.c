#include <string.h>
struct rc { char c; int x; };
void f(unsigned char *o, struct rc *s, unsigned char *m) { memcpy(m, s, 8); memcpy(o, m, 8); }
