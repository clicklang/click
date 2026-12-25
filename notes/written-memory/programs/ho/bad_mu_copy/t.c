#include <pthread.h>
#include <stdlib.h>
#include <string.h>
struct holder { pthread_mutex_t mu; int *q; };
void put(struct holder *h) { pthread_mutex_lock(&h->mu); int j; memcpy(h->q, &j, 4); pthread_mutex_unlock(&h->mu); }
int one(struct holder *h) { int x; x = 1; h->q = &x; pthread_mutex_init(&h->mu, 0); put(h); pthread_mutex_destroy(&h->mu); return x; }
