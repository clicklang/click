struct node { struct node *next; int v; };
struct node *mk(void);
void dropn(struct node *n);
void dropl(struct node *p);
int f(struct node *o) {
    int u = 0; struct node *h = o; struct node *g = 0;
    while (h != 0) { struct node *s = mk(); dropn(s); struct node *x = h->next; h->next = g; g = h; h = x; }
    u = g == 0;
    dropl(g);
    return 0;
}
