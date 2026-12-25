#include <pthread.h>
struct h { pthread_mutex_t mu; int v; };
void get(void);
void run(struct h *p) { pthread_mutex_lock(&p->mu); get(); pthread_mutex_unlock(&p->mu); }
