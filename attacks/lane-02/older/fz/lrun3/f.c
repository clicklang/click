void z(int *p);
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = 0;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        s = 2;
        z(h.p);
        i = i + 1;
    }
    return s;
}
