struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void put(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p) { struct node *q = p; put(h, p); return q == 0; }
