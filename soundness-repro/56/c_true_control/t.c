struct box { int *p; };
void mk(struct box *b, int *a) { *a = 5; b->p = a; }
int use(struct box *b, int *a) { mk(b, a); return *b->p; }
