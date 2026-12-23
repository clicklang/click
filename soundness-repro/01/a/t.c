struct wide { uint64 word; };
int32 straddle() {
    struct wide* p = calloc(1, sizeof(struct wide));
    if (p == 0) { return 0; }
    p->word = 18446744073709551615ul;
    uint8* b = (uint8*)(void*) p;
    uint8* r = realloc(b, 4);
    if (r == 0) { free(p); return 0; }
    uint8 v = r[0];
    free(r);
    return v;
}
