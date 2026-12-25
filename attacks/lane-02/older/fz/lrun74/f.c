static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = n;
    int t = k;
    struct H h; h.p = &s;
    int i = 1;
    while (i != n) {
        if (p[i] >= n) {
            inc(p);
        }
        i = i + 1;
    }
    return t;
}
