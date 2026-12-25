struct node { int val; struct node *next; };
void h(struct node *p, int *y) { } void f(struct node *p, int *y, int *z) { *z = 1; h(p, y); }
