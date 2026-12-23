#include <pthread.h>
#include <stddef.h>
struct holder { int *q; };
int *id(int *p);
void *worker(void *p) { struct holder *d = p; *d->q = 5; return NULL; }
int run(struct holder *d) { int x = 2; pthread_t h; d->q = id(&x); int rc = pthread_create(&h, NULL, worker, d); if (rc != 0) return 9; pthread_join(h, NULL); return x; }
