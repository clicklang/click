int32 f() {
    int32* p = malloc(8);
    if (p == 0) { return 0; }
    uint64 a = (uint64) p;
    int32* q = realloc(p, 4);
    if (q == 0) { free(p); return 0; }
    uint64 b = (uint64) q;
    free(q);
    if (a == b) { return 7; }
    return 0;
}
