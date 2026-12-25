void any(int *p);
static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
void z(int *p);
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = n;
    int t = 1;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        z(h.p);
        inc(h.p);
        any(p);
        i = i + 1;
    }
    return s + t;
}
