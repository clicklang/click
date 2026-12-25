#include <pthread.h>
#include <stdlib.h>
#include <string.h>
void *worker(void *p) { int *q = p; int j; memcpy(q, &j, 4); return NULL; }
int run(int *x) { *x = 1; pthread_t t; int rc = pthread_create(&t, NULL, worker, x); if (rc != 0) return 0; pthread_join(t, NULL); return *x; }
