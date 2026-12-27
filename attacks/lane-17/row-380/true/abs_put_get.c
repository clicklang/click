struct node { struct node *next; int v; };
struct hd { struct node *first; };
void put(struct hd *h, struct node *p);
void take(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p, struct node *q) { put(h, p); take(h, p); return p == q; }