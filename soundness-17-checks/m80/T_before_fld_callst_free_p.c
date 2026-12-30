struct o { int *p; int *r; int k; };
void del(struct o *b); void tick(int *z);
int f(struct o *b, struct o *e, int *w, struct o *c) { int *x = b->p; tick(&e->k); e->k = 2; int u = x == 0; del(b); return 0; }
