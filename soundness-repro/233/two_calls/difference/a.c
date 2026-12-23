struct holder { int *p; };
static void set(int *p, int v) { *p = v; }
int f(int n) {
    int i; int x = 1; int a; struct holder h; h.p = &x;
    for (i = 0; i < n; i++) { h.p = &x; }
    int *p = h.p;
    set(p, 7); a = x; set(p, 8);
    return x - a;
}
