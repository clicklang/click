#include <stdlib.h>
struct node { struct node *next; int v; };
struct hd { struct node *first; };
void put(struct hd *h, int *p);
int *take(struct hd *h);
int f(struct hd *h, int *p) { put(h, p); int *r = take(h); r[0] = 1; int c = r[0]; free(r); return c; }