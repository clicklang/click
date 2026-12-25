#include <pthread.h>
#include <stdlib.h>
#include <string.h>
struct h { int *p; }; void may(void);
int f(struct h *q) { int *n = malloc(4); if (n == 0) return 0; n[0] = 1; free(q->p); q->p = n; may(); n[0] = 1; return 0; }
