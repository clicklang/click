int32 f() {
    uint8* p = calloc(8, 1);
    if (p == 0) { return 0; }
    p[6] = 9;
    uint8* r = realloc(p, 4);
    if (r == 0) { free(p); return 0; }
    uint8 v = r[0];
    free(r);
    return v;
}
