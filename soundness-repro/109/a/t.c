#include <pthread.h>
#include <stdatomic.h>
struct ch { atomic_int ready; int n; int m; };
void pub(struct ch *q) {
    atomic_store_explicit(&q->ready, 1, memory_order_release);
}
int run(struct ch *q) {
    int flag;
    atomic_init(&q->ready, 0);
    q->n = 1;
    q->m = 0;
    pub(q);
    q->n = 2;
    flag = atomic_load_explicit(&q->ready, memory_order_acquire);
    if (flag != 0) {
        return q->n;
    }
    return 1;
}
