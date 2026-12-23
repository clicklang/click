#include <pthread.h>
#include <stddef.h>
struct object { pthread_mutex_t mu; int v; };
struct pair { struct object *l; struct object *r; };
void *ab(void *argument) {
    struct pair *p = argument;
    struct object *l = p->l;
    struct object *r = p->r;
    pthread_mutex_lock(&l->mu);
    pthread_mutex_lock(&r->mu);
    pthread_mutex_unlock(&r->mu);
    pthread_mutex_unlock(&l->mu);
    return NULL;
}
int run(void) {
    pthread_t a;
    struct object *l = malloc(sizeof(struct object));
    if (l == 0) return -1;
    struct object *r = malloc(sizeof(struct object));
    if (r == 0) { free(l); return -1; }
    struct pair *p = malloc(sizeof(struct pair));
    if (p == 0) { free(l); free(r); return -1; }
    l->v = 0;
    r->v = 0;
    pthread_mutex_init(&l->mu, 0);
    pthread_mutex_init(&r->mu, 0);
    p->l = l;
    p->r = r;
    if (pthread_create(&a, NULL, ab, p) != 0) {
        pthread_mutex_destroy(&l->mu);
        pthread_mutex_destroy(&r->mu);
        free(p); free(l); free(r);
        return 0;
    }
    pthread_mutex_lock(&r->mu);
    pthread_mutex_lock(&l->mu);
    pthread_mutex_unlock(&l->mu);
    pthread_mutex_unlock(&r->mu);
    pthread_join(a, NULL);
    pthread_mutex_destroy(&l->mu);
    pthread_mutex_destroy(&r->mu);
    free(p); free(l); free(r);
    return 1;
}
