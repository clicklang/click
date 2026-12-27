struct node { struct node *next; int v; };
void drops(struct node *p, struct node *e);
int f(struct node *p, struct node *q, struct node *e) { drops(p, e); return q == 0; }