int f(int c) {
    int i = 0;
    while (i < 10) { if (c == 5) goto out; i = 10; }
    return 1;
out:
    return 2;
}
