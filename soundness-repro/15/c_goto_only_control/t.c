int32 f(int32 c) {
    int32 i = 0;
    while (i < 10) {
        if (i == 5) goto out;
        i++;
    }
    return 1;
out:
    return 2;
}
