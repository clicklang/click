struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void clear(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p) { struct node *q = h->first; clear(h, p); return q == 0; }
