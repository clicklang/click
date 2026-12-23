#include <pthread.h>
#include <stdatomic.h>
struct ch { atomic_int ready; int m; };
struct ch *mk(int *g) {
    struct ch c;
    struct ch *p;
    p = &c;
    atomic_init(&c.ready, 0);
    return p;
}
int dirty(void) {
    int a[8];
    a[0] = 7; a[1] = 7; a[2] = 7; a[3] = 7;
    a[4] = 7; a[5] = 7; a[6] = 7; a[7] = 7;
    return a[0] + a[7];
}
int run(int *g) {
    struct ch *p;
    int flag;
    p = mk(g);
    dirty();
    flag = atomic_load_explicit(&p->ready, memory_order_acquire);
    if (flag != 0) {
        return *g;
    }
    return 42;
}
