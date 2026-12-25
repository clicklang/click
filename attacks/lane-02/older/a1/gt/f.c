int f(int x, unsigned long y) {
    if ((unsigned long)(x-5) < 200ul) {
        return x;
    }
    return 8;
}
