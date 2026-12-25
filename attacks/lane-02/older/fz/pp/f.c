void any(int *p);
void z(int *p);
struct H { int *p; };
int f(int n, int k, int *p) {
    int s = 1;
    struct H h; h.p = &s;
    int i = 0;
    while (i < n) {
        z(h.p);
        s = k;
        i = i + 1;
    }
    any(h.p);
    return s;
}
