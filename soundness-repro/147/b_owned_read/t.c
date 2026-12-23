#include <pthread.h>
#include <stddef.h>
static int g;
void *w(void *p) {
    int *n = p;
    *n = 7;
    return NULL;
}
int get(int *q) {
    int a;
    a = *q;
    return *q - a;
}
int run(int *p) {
    pthread_t t;
    int r;
    if (pthread_create(&t, NULL, w, p) != 0) {
        return 0;
    }
    r = get(p);
    pthread_join(t, NULL);
    return r;
}
