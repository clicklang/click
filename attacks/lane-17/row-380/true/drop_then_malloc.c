#include <stdlib.h>
struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p) { drop(p); struct node *m = malloc(sizeof(struct node)); if (m == 0) return 0; m->v = 1; int c = m->v; free(m); return c; }