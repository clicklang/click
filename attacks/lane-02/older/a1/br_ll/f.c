int f(int x, unsigned long y) {
    if ((unsigned long)(long)(x - 5) != 3ul) {
        if (x >= 5) return 1;
        return 0;
    }
    return 1;
}
