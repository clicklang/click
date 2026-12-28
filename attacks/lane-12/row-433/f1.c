struct node { struct node *next; int v; };
void dropn(struct node *n);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    dropn(y);
    int u = y == 0;
    dropl(v);
    return u;
}
