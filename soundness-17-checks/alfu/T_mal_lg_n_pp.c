#include <stdlib.h>
#include <string.h>
#include <stdint.h>
struct S { unsigned char *data; unsigned char *slot; struct S *next; uintptr_t u; int n; };
unsigned char *xalloc(void); void mk(unsigned char **out); void drop(unsigned char *a); void nop(void); void bump(struct S *t); void touch(struct S *t); void grow(struct S *t); void growb(struct S *t); void fill(unsigned char *p);
int f(struct S *t, struct S *w, unsigned char *r, int c) { unsigned char *p; unsigned char *o; unsigned char *q; unsigned char *x; int i; int z; o = xalloc(); drop(o); q = xalloc(); t->next = w; t->u = (uintptr_t)r; x = t->data; p = malloc(4); if (p == 0) { drop(q); return 0; } p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1; t->slot = r; i = 0; while (i < 3) { growb(t); i = i + 1; } z = p == q; drop(q); free(p); return z; }
