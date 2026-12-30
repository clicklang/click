#include <stdatomic.h>

int exchange_bit(atomic_int *p, int v) {
    return atomic_exchange(p, v);
}

int pulse(atomic_int *p) {
    exchange_bit(p, 1);
    return exchange_bit(p, 0);
}

int direct_pulse(atomic_int *p) {
    atomic_exchange(p, 1);
    return atomic_exchange(p, 0);
}

int interrupted(atomic_int *p) {
    exchange_bit(p, 1);
    pulse(p);
    return exchange_bit(p, 0);
}
