verifying "f.c";
int32 f(struct S0* s, struct S0* t) {
    views *s;
    owns t->g.f[1][0..2];
    views t->h[0][0];
    ensures s == t;
}
