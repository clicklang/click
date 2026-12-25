int f(int x, unsigned long y) {
    if ((long)(unsigned)(x - 5) != 3l) {
        if (x >= 5) return 1;
        return 0;
    }
    return 1;
}
