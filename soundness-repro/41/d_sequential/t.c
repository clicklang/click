#include <pthread.h>
#include <stddef.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void set7(struct counter *counter) {
    pthread_mutex_lock(&counter->mu);
    counter->value = 7u;
    pthread_mutex_unlock(&counter->mu);
}
void outer(struct counter *counter) { set7(counter); }
unsigned int run(struct counter *counter) {
    counter->value = 100u;
    pthread_mutex_init(&counter->mu, NULL);
    outer(counter);
    pthread_mutex_destroy(&counter->mu);
    return counter->value;
}
