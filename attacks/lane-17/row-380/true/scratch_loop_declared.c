#include <stdlib.h>
struct node { struct node *next; int v; };
int *mk(void);
int f(struct node *p, int n) { while (n > 0) { int *t = mk(); free(t); n = n - 1; } return p == 0; }