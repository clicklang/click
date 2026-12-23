#include <string.h>
struct s { _Bool b; };
int set(struct s *p, unsigned char *c) { memcpy(p, c, 1); return 0; }
int g(void) { struct s x; unsigned char c[1]; c[0] = 255; x.b = 0; set(&x, c); return x.b; }
int h(void) { int a[2]; struct s x; unsigned char c[1]; a[0] = 5; a[1] = 5; c[0] = 255; x.b = 0; set(&x, c); int i = x.b; return a[i]; }
