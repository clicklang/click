int f(int n, int k, int *p) {
    int s = 3;
    int t = n;
    int i = n;
    while (i > 0) {
        if (p[i - 1] < k) {
            break;
        }
        i = i - 1;
    }
    return s;
}
