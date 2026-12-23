#include <pthread.h>
#include <stddef.h>
static int g;
void *w(void *p) {
    int *n = p;
    *n = 7;
    return NULL;
}
int get(void) {
    int a;
    a = g;
    return g - a;
}
int run(int *p) {
    pthread_t t;
    int r;
    if (pthread_create(&t, NULL, w, p) != 0) {
        return 0;
    }
    r = get();
    pthread_join(t, NULL);
    return r;
}
int start(void) {
    g = 0;
    return run(&g);
}
