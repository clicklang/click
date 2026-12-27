struct node { struct node *next; int v; };
void drop(struct node *p);
struct node *mk(void);
int f(struct node *p, struct node *q, int n) { while (n > 0) { drop(p); p = mk(); n = n - 1; } int c = q == 0; drop(p); return c; }