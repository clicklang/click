struct box { int *d; int n; };
void make(struct box *b);
int rd(struct box *b) { return b->d[0]; }
void f(struct box *b) { make(b); rd(b); }
