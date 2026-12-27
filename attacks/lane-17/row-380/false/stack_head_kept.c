struct node { struct node *next; int v; };
struct hd { struct node *first; };
void clear(struct hd *h, struct node *p);
int f(struct hd *h, struct node *p) { struct node *q = p; clear(h, p); return q == 0; }