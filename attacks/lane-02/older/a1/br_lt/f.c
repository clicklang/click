int f(int x, unsigned long y) {
    if ((unsigned long)(x - 5) < 200ul) {
        if (x >= 5) return 1;
        return 0;
    }
    return 1;
}
