struct node { struct node *next; int v; };
void free(void *p);
void dropl(struct node *p);
int f(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    free(y);
    dropl(v);
    return 0;
}
