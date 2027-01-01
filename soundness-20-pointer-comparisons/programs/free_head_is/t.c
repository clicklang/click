struct node { struct node *next; int v; };
struct pool { struct node *free; };
int f(struct pool *p, struct node *x) { return p->free == x; }
