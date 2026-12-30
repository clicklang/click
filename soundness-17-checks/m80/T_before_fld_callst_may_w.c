struct o { int *p; int *r; int k; };
void del(struct o *b); void tick(int *z);
int f(struct o *b, struct o *e, int *w, struct o *c) { tick(&e->k); e->k = 2; int u = w == 0; del(b); return 0; }
