#include <pthread.h>
#include <stdatomic.h>
struct ch { atomic_int ready; int m; };
int run(struct ch *p, int *g) {
    int flag;
    atomic_init(&p->ready, 0);
    flag = atomic_load_explicit(&p->ready, memory_order_acquire);
    if (flag != 0) {
        return *g;
    }
    return 42;
}
