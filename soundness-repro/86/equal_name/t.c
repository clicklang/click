void *malloc(unsigned long); void free(void *);
int *id(int *p) { return p; }
int f(void) {
    int *p = malloc(16); if (!p) return 1;
    int *q = id(p);
    free(p);
    int *r = malloc(16); if (!r) return 1;
    int d = q != r;
    free(r);
    return d;
}
