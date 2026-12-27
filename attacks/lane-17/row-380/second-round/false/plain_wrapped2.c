struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void drop(struct node *p);
int f(struct node *p, struct node *q) { drop(p); return q == 0; }
