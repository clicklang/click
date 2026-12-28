struct node { struct node *next; int v; };
void free(void *p);
void dropn(struct node *n);
void use(struct node *v, struct node *y);
void drop2(struct node *v);
int f(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    dropn(y);
    drop2(v);
    return 0;
}
