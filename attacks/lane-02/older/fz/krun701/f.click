verifying "f.c";
int32 f(struct S0* s) {
    owns *s;
    ensures result >= old(s->h[0].h[0].f[0]);
}
