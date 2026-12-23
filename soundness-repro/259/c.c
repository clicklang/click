#include <pthread.h>
struct holder { pthread_mutex_t mu; int *q; };
void put(struct holder *h, int v) { pthread_mutex_lock(&h->mu); *h->q = v; pthread_mutex_unlock(&h->mu); }
int one(struct holder *h) { int x = 2; h->q = &x; pthread_mutex_init(&h->mu, 0); put(h, 5); pthread_mutex_destroy(&h->mu); return x; }
