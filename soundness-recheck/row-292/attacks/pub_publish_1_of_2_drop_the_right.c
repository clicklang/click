#include <pthread.h>
#include <stdatomic.h>
void get(void);
struct ch { atomic_int ready; };
int run(struct ch *c) { atomic_init(&c->ready, 0); atomic_store_explicit(&c->ready, 1, memory_order_release); return 0; }
