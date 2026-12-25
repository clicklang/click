#include <pthread.h>
#include <stdlib.h>
#include <string.h>
struct s { int a; int b; }; void *worker(void *p) { struct s *q = p; struct s j; j.a = 1; j.b = 3; *q = j; return NULL; }
int run(struct s *x) { x->a = 1; x->b = 2; pthread_t t; int rc = pthread_create(&t, NULL, worker, x); if (rc != 0) return 0; pthread_join(t, NULL); return x->b; }
