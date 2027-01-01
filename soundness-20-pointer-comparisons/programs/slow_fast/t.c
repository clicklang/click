struct node { struct node *next; int v; };
int f(struct node *s, struct node *q) { struct node *a = s->next; struct node *b = q->next; return a == b; }
