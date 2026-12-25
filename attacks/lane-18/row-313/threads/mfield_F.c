#include <pthread.h>
#include <stddef.h>
struct box { pthread_mutex_t mu; int n; };
void f(struct box *p, int *d, int *slot) { pthread_mutex_lock(&p->mu); if (p->n == 1) { p->n = 2; pthread_mutex_unlock(&p->mu); pthread_mutex_lock(&p->mu); } pthread_mutex_unlock(&p->mu); }
