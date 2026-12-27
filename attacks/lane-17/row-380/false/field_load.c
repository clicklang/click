struct node { struct node *next; int v; };
void drop(struct node *p);
struct hd { struct node *first; };
int f(struct hd *h) { struct node *q = h->first; drop(h->first); return q == 0; }