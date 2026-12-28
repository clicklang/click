struct node { struct node *next; int v; };
extern void free(void *p);
extern void dropn(struct node *y);
extern void dropl(struct node *v);
int f(struct node *y, struct node *v) {
    dropn(y);
    dropl(v);
    return 0;
}
