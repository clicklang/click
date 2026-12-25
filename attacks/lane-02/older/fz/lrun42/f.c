static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }
void z(int *p);
int f(int n, int k, int *p) {
    int s = k;
    int t = 0;
    int i = 0;
    while (i < n) {
        p[i] = p[i];
        p[i] = i + 1;
        z(&p[i]);
        int j = 0;
        while (j < 2) {
            inc(p);
            j = j + 1;
        }
        p[i] = t + 1;
        i = i + 1;
    }
    return s + t;
}
