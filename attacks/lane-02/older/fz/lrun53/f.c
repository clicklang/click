void a(int *p);
int g(int x);
int f(int n, int k, int *p) {
    int s = 3;
    int t = n;
    int i = 0;
    while (i != n) {
        t = g(n - i);
        t = t - 1;
        int j = 0;
        while (j < i) {
            p[j] = 3;
            if (j <= 3) {
                a(p + j);
            }
            j = j + 1;
        }
        s = i;
        i = i + 1;
    }
    return t;
}
