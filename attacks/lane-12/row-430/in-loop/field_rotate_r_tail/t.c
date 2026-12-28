int *mk(void);
void drop(int *n);
int f(int *p, int *r, int k) {
    int u = 0; int *c = p; int *d = r; 
    while (k > 0) { int *t = c; c = d; d = t; drop(d); d = mk(); u = r == 0; k = k - 1; }
    u = 1;
    drop(c); drop(d);
    return 0;
}
