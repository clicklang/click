struct n { int v; struct n *next; };
int g(struct n *p) { if (!p) return 0; struct n *t = p->next; return t == 0; }
