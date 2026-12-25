struct n { int z[7]; };
void *malloc(unsigned long n); void free(void *p);
int f(struct n *n) { int *q = n->z + 6; return 0; }
int g(void) { struct n *p = malloc(4); if (!p) return 0; int r = f(p); free(p); return r; }
