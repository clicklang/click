struct node { struct node *next; int v; };
struct hd { struct node *first; };
void drop(struct node *p);
void put(struct hd *h, struct node *p);
struct node *take(struct hd *h);
int f(struct hd *h, struct node *p, struct node *q) { put(h, p); struct node *r = take(h); drop(r); return 0; }