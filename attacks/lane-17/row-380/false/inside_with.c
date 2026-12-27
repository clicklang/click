struct node { struct node *next; int v; };
struct hd { struct node *first; };
void drop(struct node *p);
int f(struct hd *h, struct node *p) { drop(p); return h->first == 0; }