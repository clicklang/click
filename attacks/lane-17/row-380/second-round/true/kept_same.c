struct node { struct node *next; int v; };
struct hd { struct node *first; int n; };
void sort(struct node *p);
int f(struct node *p, struct node *q) { sort(p); sort(p); return q == 0; }
