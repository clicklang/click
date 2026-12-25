int f(int x, unsigned long y) {
    if ((long)(unsigned)(x - 5) != 3l) {
        return x;
    }
    return 8;
}
