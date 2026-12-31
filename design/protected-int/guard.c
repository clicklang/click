#include <stdatomic.h>

void init(atomic_int *p, int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void lock(atomic_int *p, int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {
    }
}

void unlock(atomic_int *p, int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void set(atomic_int *p, int *data) {
    lock(p, data);
    *data = 42;
    unlock(p, data);
}

void run(atomic_int *p, int *data) {
    init(p, data);
    set(p, data);
}
