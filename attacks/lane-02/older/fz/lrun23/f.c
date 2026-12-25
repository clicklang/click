int f(int n, int k, int *p) {
    int s = 3;
    int t = k;
    int i = 1;
    while (i < n) {
        s = n - i;
        i = i + 1;
    }
    return i;
}
