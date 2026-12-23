#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
struct q { atomic_int ready; int payload; };
int take(struct q *q) {
    if (atomic_load_explicit(&q->ready, memory_order_acquire) == 0) { return 3; }
    return q->payload;
}
