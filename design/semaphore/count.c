#include <stdatomic.h>
#include <limits.h>

// Zero means an update is in progress. Otherwise the count is encoded as n + 1.
void count_init(atomic_int *p, int n) {
    atomic_exchange(p, n + 1);
}

static int take_count(atomic_int *p) {
    return atomic_exchange(p, 0);
}

static void put_count(atomic_int *p, int encoded) {
    atomic_exchange(p, encoded);
}

int count_try_wait(atomic_int *p) {
    int v = take_count(p);
    if (v == 0) return 0;
    if (v == 1) {
        put_count(p, v);
        return 0;
    }
    put_count(p, v - 1);
    return 1;
}

void count_wait(atomic_int *p) {
    while (!count_try_wait(p)) {
    }
}

int count_try_post(atomic_int *p) {
    int v = take_count(p);
    if (v == 0) return 0;
    if (v == INT_MAX) {
        put_count(p, v);
        return 0;
    }
    put_count(p, v + 1);
    return 1;
}

void count_post(atomic_int *p) {
    while (!count_try_post(p)) {
    }
}

// Example client. Needs two available permits to finish without another poster.
void count_round_trip_two(atomic_int *p) {
    count_wait(p);
    count_wait(p);
    count_post(p);
    count_post(p);
}
