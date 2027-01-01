struct ctx { int *cur; };
int f(struct ctx *c, int *me) { if (c->cur != me) return 0; c->cur = 0; return 1; }
