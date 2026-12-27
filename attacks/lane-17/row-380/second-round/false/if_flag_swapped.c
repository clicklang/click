struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void dropk(struct node *p, int k);
int f(struct node *p, struct node *q, int k) { dropk(p, k); return q == 0; }
