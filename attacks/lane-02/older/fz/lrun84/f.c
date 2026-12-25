static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = 0;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        if (p[i] >= s) {
            break;
        }
        int j = 0;
        while (j < i) {
            p[j] = n;
            p[j] = j;
            j = j + 1;
        }
        inc(p);
        i = i + 1;
    }
    return i;
}
