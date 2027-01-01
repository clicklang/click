struct ring { int *rd; int *wr; int *b; };
int f(struct ring *r) { return r->rd == r->wr; }
