verifying "f.c";
int32 g(int32* u, int32 k) {
    owns u[0..1];
    ensures *u == 2;
    ensures result == 3;
}
int32 f(struct S* s) {
    owns s->q;
    ensures result != 7;
}
