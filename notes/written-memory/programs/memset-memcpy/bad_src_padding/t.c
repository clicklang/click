#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(unsigned char *o, unsigned char *s) { cp((struct rc *)(void *)s); memcpy(o, s, 8); }
