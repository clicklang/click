#include <stdlib.h>
struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p, struct node *q) { struct node *r = 0; while (p != 0) { struct node *next = p->next; p->next = r; r = p; p = next; } int c = r == q; drop(r); return c; }