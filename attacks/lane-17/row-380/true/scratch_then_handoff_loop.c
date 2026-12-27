#include <stdlib.h>
struct node { struct node *next; int v; };
struct hd { struct node *first; };
int *mk(void);
void put(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p, struct node *q, int n) { put(h, p); while (n > 0) { int *t = mk(); free(t); n = n - 1; } return n == 0; }