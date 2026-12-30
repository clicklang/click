struct o { int *p; int *r; int k; };
void del(struct o *b); void tick(int *z);
int f(struct o *b, struct o *e, int *w, struct o *c) { int *x = b->r; tick(&e->k); e->k = 2; del(c); int u = x == 0; return 0; }
