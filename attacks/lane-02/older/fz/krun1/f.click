verifying "f.c";
int32 f(struct S0* s, struct S0* t) {
    owns s->g.f;
    owns *t;
    ensures t->f[1][0] != old(t->g.g[1][2]);
}
