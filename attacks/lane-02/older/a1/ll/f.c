int f(int x, unsigned long y) {
    if ((unsigned long)(long)(x - 5) != 3ul) {
        return x;
    }
    return 8;
}
