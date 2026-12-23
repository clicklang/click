int32 f(int32* m, int32 n) {
    int32* p = malloc(4);
    int32 r;
    int32 i;
    if (p == 0) { return 1; }
    p[0] = 1;
    i = 0;
    while (i < n) { m[0] = 2; p[0] = 7; i = i + 1; }
    r = p[0];
    free(p);
    return r;
}
