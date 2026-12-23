#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *p) { struct cell *q = p; q->value = 77; return NULL; }
void sink(struct cell *p) { }
int run(struct cell *p) {
    pthread_t h; int i = 0; int rc;
    rc = pthread_create(&h, NULL, worker, p);
    if (rc != 0) return 0;
    while (i < 2) { pthread_join(h, NULL); sink(p); i++; }
    pthread_join(h, NULL); sink(p);
    return 1;
}
