#include <stdlib.h>
struct s { long double x; unsigned long a; unsigned long b; };
void set(struct s *q);
int f(void) { unsigned char *c = malloc(64); if (!c) return 5; void *v = c + 16; struct s *q = v; q->a = 0; q->b = 0; set(q); int r = q->a + q->b; free(c); return r; }
