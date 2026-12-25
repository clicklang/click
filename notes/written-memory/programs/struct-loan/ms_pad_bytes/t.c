#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(unsigned char *o) { memset(o, 0, 8); cp((struct rc *)(void *)o); }
