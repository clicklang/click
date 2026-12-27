struct node { struct node *next; int v; };
void drop(struct node *p);
int f(struct node *p) { if (p == 0) { drop(p); return p == 0; } drop(p); return 0; }