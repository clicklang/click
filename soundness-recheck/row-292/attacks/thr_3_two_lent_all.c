#include <pthread.h>
#include <stddef.h>
void get(void);
void *worker(void *u) { return NULL; }
int run(void) { pthread_t h; if (pthread_create(&h, NULL, worker, NULL) != 0) return 0; (void)pthread_join(h, NULL); return 1; }
