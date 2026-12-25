int f(int x, unsigned long y) {
    if ((unsigned long)(x - 5) < 200ul) {
        return 100 / x;
    }
    return 0;
}
