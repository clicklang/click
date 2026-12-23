#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
struct channel { atomic_int ready; int occ[1]; int done; };
void *consumer(void *argument) {
    struct channel *c = argument;
    c->done = 0;
    if (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) { 
        return NULL;
    }
    c->occ[0] = 0;
    c->done = 1;
    return NULL;
}
void run(struct channel *c, int *data) {
    pthread_t thread;
    int got;
    atomic_init(&c->ready, 0);
    if (pthread_create(&thread, NULL, consumer, c) != 0) return;
    c->occ[0] = 1;
    atomic_store_explicit(&c->ready, 1, memory_order_release);
    pthread_join(thread, NULL);
    got = c->done;
    if (got != 0) {
        data[0] = 7;
    }
}

