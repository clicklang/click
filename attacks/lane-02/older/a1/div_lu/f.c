int f(int x, unsigned long y) {
    if ((long)(unsigned)(x - 5) != 3l) {
        return 100 / x;
    }
    return 0;
}
