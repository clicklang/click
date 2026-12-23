struct node { struct node *next; };
int caller(struct node *p, const int *slot, int *r) { *r = 1; return 1; }
