struct node { struct node *next; int v; };
struct pool { struct node *free; };
int f(struct pool *p, struct node *x) { if (p->free == x) return 0; x->next = p->free; p->free = x; return 1; }
