#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
void f(struct rc *d) { memset(d, 0, sizeof(*d)); d->x = 1; }
