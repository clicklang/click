struct node { struct node *next; int v; };
struct hd { struct node *first; };
void put(struct hd *h, int *p);
void take(struct hd *h, int *p);
int f(struct hd *h, int *p, int *q) { put(h, p); take(h, p); return p == q; }