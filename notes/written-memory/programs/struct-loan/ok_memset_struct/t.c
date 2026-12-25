#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
int f(struct rc *d) { memset(d, 0, sizeof(*d)); cp(d); return d->x; }
