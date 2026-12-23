int own(int *y, unsigned long w) { return 0; }
int two(int *x, int *y, unsigned long w) { return 0; }
int run(void) {
    int x[1]; int y[1]; unsigned long w;
    x[0] = 3; y[0] = 4;
    w = (unsigned long)(x + 1);
    if (w == (unsigned long)y) { own(y, w); two(x, y, w); return 7; }
    return 5;
}
