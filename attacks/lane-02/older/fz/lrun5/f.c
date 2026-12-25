void see(int *p);
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = 0;
    int t = 3;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        s = n - i;
        if (p[i] != 1) {
            break;
        }
        see(h.p);
        i = i + 1;
    }
    return t;
}
