struct ring { int *rd; int *wr; int buf[8]; };
int f(struct ring *r) { return r->rd == r->wr; }
