struct node { struct node *next; int v; };
void free(void *p);
void dropn(struct node *y);
void dropr(struct node *p, struct node *q);
int f(struct node *y, struct node *v) {
    int i = 0;
    while (i < 2) { i = i + 1; }
    dropn(y);
    
    return 0;
}
