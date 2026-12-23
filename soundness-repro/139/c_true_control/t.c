#include <string.h>
struct s { unsigned char b; };
int set(struct s *p, unsigned char *c) { memcpy(p, c, 1); return 0; }
int g(void) { struct s x; unsigned char c[1]; c[0] = 255; x.b = 0; set(&x, c); return x.b; }
