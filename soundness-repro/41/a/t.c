#include <pthread.h>
#include <stddef.h>
struct counter { pthread_mutex_t mu; unsigned int value; unsigned int seen; };
void *observer(void *argument) {
    struct counter *counter = argument;
    pthread_mutex_lock(&counter->mu);
    counter->seen = counter->value;
    pthread_mutex_unlock(&counter->mu);
    return NULL;
}
void *increment(void *argument) {
    struct counter *counter = argument;
    pthread_mutex_lock(&counter->mu);
    counter->value = 7u;
    pthread_mutex_unlock(&counter->mu);
    return NULL;
}
unsigned int run(struct counter *counter) {
    pthread_t first;
    pthread_t second;
    counter->value = 100u;
    pthread_mutex_init(&counter->mu, NULL);
    if (pthread_create(&first, NULL, observer, counter) != 0) {
        pthread_mutex_destroy(&counter->mu);
        return 100u;
    }
    if (pthread_create(&second, NULL, increment, counter) != 0) {
        pthread_join(first, NULL);
        pthread_mutex_destroy(&counter->mu);
        return 100u;
    }
    pthread_join(first, NULL);
    pthread_join(second, NULL);
    pthread_mutex_destroy(&counter->mu);
    return counter->seen;
}
