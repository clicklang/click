struct node { struct node *next; int v; };
struct hd { struct node *first; };
void dropb(struct hd *h);
int f(struct hd *h, struct node *q) { dropb(h); return q == 0; }