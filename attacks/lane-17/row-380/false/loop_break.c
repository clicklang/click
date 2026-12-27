#include <stdlib.h>
struct node { struct node *next; int v; };
int f(struct node *p, struct node *q) { while (1) { if (p == 0) break; struct node *next = p->next; free(p); p = next; } return q == 0; }