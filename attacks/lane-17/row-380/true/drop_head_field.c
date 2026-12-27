struct node { struct node *next; int v; };
struct hd { struct node *first; };
void drop(struct node *p);
int f(struct hd *h) { drop(h->first); h->first = 0; return h->first == 0; }