int f(int n, int k, int *p) {
    int s = 3;
    int t = k;
    int i = 0;
    while (i < n && s < 50) {
        t = n - i;
        int j = 0;
        while (j < k) {
            if (t >= k) {
                break;
            }
            if (p[j] != n) {
                p[j] = s;
            } else {
                p[j] = s + 1;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    return s;
}
