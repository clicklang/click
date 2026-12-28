int *mk(void);
void drop(int *n);
int f(int *p, int *r, int k) {
    int u = 0; int *c = p; int *d = r; 
    while (k > 0) { u = p == 0; int *t = mk(); drop(c); c = t; k = k - 1; }
    u = 1;
    drop(c); drop(d);
    return 0;
}
