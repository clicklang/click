struct c { int *key; int v; };
int f(struct c *c, int *k) { if (c->key == k) return c->v; c->key = k; c->v = *k; return *k; }
