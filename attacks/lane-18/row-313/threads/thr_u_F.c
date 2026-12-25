#include <pthread.h>
#include <stddef.h>
struct box { pthread_mutex_t mu; int n; };
struct cell { int n; int *d; };
void *worker(void *argument) { struct cell *c = argument; c->n = 2; return NULL; }
int run(struct cell *c, int *slot) { pthread_t handle; if (pthread_create(&handle, NULL, worker, c) != 0) return 0; (void)pthread_join(handle, NULL); return 1; }
