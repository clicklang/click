struct node { int v; int w; };
int remove(struct node *n);
int f(void) { struct node x; x.v = 1; x.w = 2; remove(&x); return x.v; }
