#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(unsigned char *o) { cp((struct rc *)(void *)o); o[1] = 1; o[2] = 1; o[3] = 1; }
