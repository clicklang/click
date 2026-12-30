/* Enumerate the six orders of two calls to pulse on one atomic cell. */
#include <stdatomic.h>
#include <stdio.h>

int exchange_bit(atomic_int *p, int v);
int pulse(atomic_int *p);
int direct_pulse(atomic_int *p);
int interrupted(atomic_int *p);

int main(void) {
    const struct {
        const char *order;
        int a, b;
    } cases[] = {
        {"AABB", 1, 1}, {"ABAB", 1, 0}, {"ABBA", 0, 1},
        {"BAAB", 1, 0}, {"BABA", 0, 1}, {"BBAA", 1, 1},
    };
    for (int initial = 0; initial <= 1; ++initial) {
        atomic_int bit = initial;
        if (pulse(&bit) != 1 || atomic_load(&bit) != 0) return 1;
        atomic_store(&bit, initial);
        if (direct_pulse(&bit) != 1 || atomic_load(&bit) != 0) return 1;
        atomic_store(&bit, initial);
        if (interrupted(&bit) != 0 || atomic_load(&bit) != 0) return 1;

        for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
            atomic_store(&bit, initial);
            int steps[2] = {0};
            int result[2] = {-1, -1};
            for (int j = 0; j < 4; ++j) {
                int caller = cases[i].order[j] == 'A' ? 0 : 1;
                int desired = steps[caller]++ == 0 ? 1 : 0;
                int old = exchange_bit(&bit, desired);
                if (old != 0 && old != 1) return 1;
                if (desired == 0) result[caller] = old;
            }
            printf("initial=%d order=%s A=%d B=%d\n",
                   initial, cases[i].order, result[0], result[1]);
            if (steps[0] != 2 || steps[1] != 2 || atomic_load(&bit) != 0) return 1;
            if (result[0] != cases[i].a || result[1] != cases[i].b) return 1;
        }
    }
    return 0;
}
