#include <pthread.h>
#include <stdlib.h>
#include <string.h>
struct h { int *p; }; void *worker(void *a) { struct h *q = a; int *n = malloc(4); if (n == 0) return NULL; *n = 1; free(q->p); q->p = n; return NULL; }
int run(struct h *x) { pthread_t t; int rc = pthread_create(&t, NULL, worker, x); if (rc != 0) return 0; pthread_join(t, NULL); return x->p[0]; }
