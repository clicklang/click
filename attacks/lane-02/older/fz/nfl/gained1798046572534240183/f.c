static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = 1;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        s = i;
        inc(h.p);
        i = i + 1;
    }
    return s;
}
