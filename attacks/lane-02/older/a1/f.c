int f(int x) {
    if ((unsigned long)(x - 5) != 3ul) {
        return x;
    }
    return 8;
}
