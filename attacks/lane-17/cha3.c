struct node { struct node *next; };
void touch(struct node *p) {}
int caller(struct node *p, const int *slot) { int x; x = 1; return x; }
