struct box { int *p; };
void renew(struct box *b);
int f(struct box *b, int *q) { renew(b); return 0; }
