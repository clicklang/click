struct node { struct node *next; int v; };
#include <stdlib.h>
void drop(struct node *p);
int f(struct node *p, struct node *q) { drop(p); struct node *m = malloc(sizeof(struct node)); if (m == 0) return 7; struct node *t = q; if (0) t = m; m->v = 1; if (0) t->v = 7; else m->v = 7; int x = m->v; free(m); return x; }