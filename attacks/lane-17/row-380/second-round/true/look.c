struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
int look(struct node *p);
int f(struct node *p, struct node *q) { int r = look(p); return q == 0; }
