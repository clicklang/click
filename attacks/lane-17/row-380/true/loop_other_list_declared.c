#include <stdlib.h>
struct node { struct node *next; int v; };
int f(struct node *p, struct node *r) { while (p != 0) { struct node *next = p->next; free(p); p = next; } return r == 0; }