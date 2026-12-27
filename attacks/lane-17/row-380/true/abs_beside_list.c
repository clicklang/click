struct node { struct node *next; int v; };
struct hd { struct node *first; };
void put(struct hd *h, struct node *p, struct node *r);
int f(struct hd *h, struct node *p, struct node *q, struct node *r) { put(h, p, r); return p == q; }