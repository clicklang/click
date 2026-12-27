struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void eat(struct node *p, struct node *q);
int f(struct node *p, struct node *q) { eat(p, q); return q == 0; }
