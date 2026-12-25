static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = n;
    int t = 3;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        inc(h.p);
        p[i] = n - i;
        s = t + i;
        i = i + 1;
    }
    return i;
}
