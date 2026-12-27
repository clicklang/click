#include <stdlib.h>
struct node { struct node *next; int v; };
struct hd { struct node *first; };
int f(struct hd *h) { struct node *q = h->first; while (h->first != 0) { struct node *next = h->first->next; free(h->first); h->first = next; } return q == 0; }