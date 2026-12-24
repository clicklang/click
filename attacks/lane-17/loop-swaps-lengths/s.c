int f(int *d, int k) {
    int i; int j; int t;
    i = 1; j = 0;
    while (k > 0) { t = i; i = j; j = t; k = k - 1; }
    return 1;
}
