int f(int n, int k, int *p) {
    int s = 0;
    int t = 0;
    int i = n;
    while (i > 0) {
        if (s < 5) {
            p[i - 1] = s + i;
        } else {
            s = p[i - 1];
        }
        i = i - 1;
    }
    return t;
}
