int32* fresh_int(void);
int32* mk(int32** slot) { int32* q = fresh_int(); *slot = q; return q; }
int32 g(int32** slot) {
    int32* q = mk(slot);
    int32 r = 0;
    if (*slot == q) { r = 7; }
    free(q);
    return r;
}
