struct node { struct node *next; int v; };
void dropn(struct node *n);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    dropl(v);
    int u = v->v;
    dropn(y);
    return u;
}
