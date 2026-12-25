struct n { int v; struct n *next; };
int g(struct n *p) { if (!p) return 0; int r = p->v; return r; }
