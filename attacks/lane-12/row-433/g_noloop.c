struct node { struct node *next; int v; };
void dropn(struct node *n);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    dropn(y);
    dropl(v);
    return 0;
}
