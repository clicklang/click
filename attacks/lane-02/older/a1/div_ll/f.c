int f(int x, unsigned long y) {
    if ((unsigned long)(long)(x - 5) != 3ul) {
        return 100 / x;
    }
    return 0;
}
