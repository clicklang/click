#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

struct counter {
    atomic_int flag;
    unsigned int value;
};

void init(atomic_int *p, unsigned int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void lock(atomic_int *p, unsigned int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {
    }
}

void unlock(atomic_int *p, unsigned int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void *increment(void *arg) {
    struct counter *counter = arg;
    lock(&counter->flag, &counter->value);
    counter->value = counter->value + 1u;
    unlock(&counter->flag, &counter->value);
    return NULL;
}

int run_pair(struct counter *counter) {
    pthread_t first;
    pthread_t second;
    if (pthread_create(&first, NULL, increment, counter) != 0) return 0;
    if (pthread_create(&second, NULL, increment, counter) != 0) {
        (void)pthread_join(first, NULL);
        return 0;
    }
    (void)pthread_join(first, NULL);
    (void)pthread_join(second, NULL);
    return 1;
}

int increment_twice(struct counter *counter) {
    counter->value = 0;
    init(&counter->flag, &counter->value);
    return run_pair(counter);
}
