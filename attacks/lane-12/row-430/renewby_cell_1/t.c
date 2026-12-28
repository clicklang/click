struct box { int *cell; };
int *mk(void);
void drop(int *n);
void touch(struct box *b);
void keep(struct box *b);
int f(struct box *b, int k) {
    int u = 0; int *p = b->cell;
    while (k > 0) { int *t = mk(); drop(b->cell); b->cell = t; k = k - 1; }
    u = b->cell == 0;
    return 0;
}
