#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(int *o, struct rc *s) { cp(s); memcpy(o, s, 8); }
