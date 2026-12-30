#include <stdatomic.h>

// The flag is an initialized atomic_int. Set it up before publication.
void spin_init(atomic_int *p) {
    atomic_exchange(p, 1);
}

int try_lock(atomic_int *p) {
    return atomic_exchange(p, 0);
}

void lock(atomic_int *p) {
    while (!try_lock(p)) {
    }
}

void unlock(atomic_int *p) {
    atomic_exchange(p, 1);
}

int try_round_trip(atomic_int *p) {
    if (!try_lock(p)) return 0;
    unlock(p);
    return 1;
}
