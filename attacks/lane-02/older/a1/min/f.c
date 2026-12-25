int f(int x) {
    if ((unsigned long)(x - 5) != 3ul) {
        return 100 / x;
    }
    return 0;
}
int g(int x) {
    if ((unsigned long)(x - 5) != 3ul) {
        if (x >= 5) {
            return 1;
        }
        return 0;
    }
    return 1;
}
