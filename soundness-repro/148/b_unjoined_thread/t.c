#include <pthread.h>
#include <stddef.h>
void may(int32* x);
void *w(void *p) { int *n = p; *n = 7; return NULL; }
int32 f(int32* x) { pthread_t t; int32* p = malloc(4); if (p == 0) { return 0; } *p = 1; if (pthread_create(&t, NULL, w, p) != 0) { free(p); return 0; } may(x); pthread_join(t, NULL); free(p); return 0; }
