struct box { int *p; };
void mk(struct box *b) { int a; a = 5; b->p = &a; }
int use(struct box *b) { mk(b); return *b->p; }
