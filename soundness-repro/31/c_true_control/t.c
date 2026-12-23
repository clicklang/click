struct box { int32* data; int32 n; };
int32* take(struct box* s) { int32* p = s->data; s->data = 0; return p; }
int32 g(struct box* s, int32* held) {
    int32* q = take(s);
    int32 r = 0;
    if (q == held) { r = 7; }
    free(q);
    return r;
}
