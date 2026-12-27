struct node { struct node *next; int v; };
struct node *del(struct node *p, int k);
void drop(struct node *p);
int f(struct node *p) { p = del(p, 3); p = del(p, 4); int c = p == 0; drop(p); return c; }