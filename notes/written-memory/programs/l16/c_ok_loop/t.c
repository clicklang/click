struct box { int *d; int n; };
void make(struct box *b);
int rd(struct box *b) { return b->d[0]; }
void f(struct box *b) { int i; i = 0; while (i < 2) { make(b); i = i + 1; } }
