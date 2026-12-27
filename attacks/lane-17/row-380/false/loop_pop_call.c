#include <stdlib.h>
struct node { struct node *next; int v; };
struct node *pop(struct node *p);
int f(struct node *p, struct node *q) { while (p != 0) { p = pop(p); } return q == 0; }