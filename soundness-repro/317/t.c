#include <string.h>
struct s { int a; _Bool b; };
int get(struct s *v) { return v->b; }
int f(void) { unsigned char x[8] = {2,2,2,2,2,2,2,2}; struct s v; memcpy(&v, x, 8); int r = get(&v); return r == 0 || r == 1; }
