struct box { int *p; };
void set(struct box *b, int *n);
int g(struct box *b, int *n) { int *o = b->p; set(b, n); return b->p == o; }
int take(struct box *b) { return 0; }
