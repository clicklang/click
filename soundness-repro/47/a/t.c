int32* touch(int32* p, int32** slot) { *slot = p; return p; }
void idle(int32** slot) { }
int32 g(int32** slot) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    p[0] = 1;
    int32* q = touch(p, slot);
    idle(slot);
    int32 r = 0;
    if (*slot == p) { r = 7; }
    free(q);
    return r;
}
