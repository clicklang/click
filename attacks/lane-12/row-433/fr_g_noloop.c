struct node { struct node *next; int v; };
void free(void *p);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    free(y);
    dropl(v);
    return 0;
}
