struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void t(struct node *p);
int f(struct node *p, struct node *q) { t(p); return q == 0; }
