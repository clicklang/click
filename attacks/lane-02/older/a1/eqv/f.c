int f(int x, unsigned long y) {
    if ((unsigned long)(x - 5) != y) {
        return x;
    }
    return 8;
}
