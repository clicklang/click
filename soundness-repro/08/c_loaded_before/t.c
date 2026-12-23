struct box { int32* data; int32 n; };
int32 f(struct box* s) {
    int32 y[2];
    y[0] = 1;
    uint64 a = (uint64) s->data;
    uint64 b = (uint64) (y + 0);
    if (a == b) { return 7; }
    return 0;
}
