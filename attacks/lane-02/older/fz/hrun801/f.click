verifying "f.c";
int32 g(struct S* u, int32* v, int32 k) {
    owns u->q;
    views u->b[0..2];
    owns u->a;
    views v[0..1];
    owns G1;
    ensures u->a == old(u->a);
    ensures result <= 7;
    ensures result == u->b[1];
}
int32 f(int32* p, int32* q, struct S* s, int32 k2) {
    owns p[0..1];
    views q[0..1];
    owns *s;
    owns s->q[0..1];
    owns G0;
    owns G1;
    requires s->b[1] == 0;
    ensures 0 == 0;
}
