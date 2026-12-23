#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>
struct k { pthread_mutex_t mu; int *q; };
void lend(int *q) { }
void drop(int *q) { }
void put(struct k *p, int *q) { pthread_mutex_lock(&p->mu); p->q = q; pthread_mutex_unlock(&p->mu); }
int get(struct k *p) { int r; pthread_mutex_lock(&p->mu); r = *p->q; pthread_mutex_unlock(&p->mu); return r; }
int run(struct k *p, int *first, int *y) { *y = 42; p->q = first; pthread_mutex_init(&p->mu, NULL); lend(y); put(p, y); drop(y); free(y); int r = get(p); pthread_mutex_destroy(&p->mu); return r; }
