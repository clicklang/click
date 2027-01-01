struct rb { unsigned long pc; struct rb *r; struct rb *l; };
int f(const struct rb *n) { return n->pc == (unsigned long)n; }
