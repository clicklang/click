#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d);
int f(void) { struct rc a; memset(&a, 0, sizeof(a)); a.x = 3; cp(&a); return 0; }
