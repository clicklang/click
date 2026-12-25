struct box { int *d; int n; };
void make(struct box *b);
int rv(int *d) { return d[0]; }
int rd(struct box *b) { return b->d[0]; }
void f(struct box *b) { make(b); rv(b->d); }
