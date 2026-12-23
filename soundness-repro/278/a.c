static int *g(void) { int v = 3; return &v; }
int f(int n) {
    int x = 1;
    int *p = &x;
    int i = 0;
    while (i < n) { p = g(); i = i + 1; }
    return p != 0;
}
