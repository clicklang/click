struct n { int *d; int k; };
int g(struct n *s) { if (!s->d) return 0; int r = *s->d; return r; }
