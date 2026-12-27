#include <stdlib.h>
struct node { struct node *next; int v; };
int f(struct node *p, struct node *q) { int c = 0; while (p != 0) { struct node *next = p->next; free(p); p = next; c = q == 0; } return 0; }