struct n { int v; struct n *next; };
int g(struct n *p) { if (!p) return 0; struct n *q = p->next; if (!q) return 0; int r = q->v; return r; }
