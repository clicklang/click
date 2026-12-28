#include <stdlib.h>
struct box { int *cell; };
int *mk(void);
void drop(int *n);
void touch(struct box *b) {
    int *n = mk();
    drop(b->cell);
    b->cell = n;
}
int f(struct box *b) {
    int u = 0; int *p = b->cell;
    touch(b);
    int *q = p; return 0;
}
