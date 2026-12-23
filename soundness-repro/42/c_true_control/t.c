#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
int peek(atomic_int *flag) {
    int v;
    v = atomic_load_explicit(flag, memory_order_acquire);
    return 0;
}
int live(atomic_int *flag) { int r; r = peek(flag); return r; }
