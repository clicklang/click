resource rec(q: struct s*) { owns uninitialized(*q); }
verifying "t.c";
int32 f(struct s* p, struct s* z) {
    owns uninitialized(p[0..1]);
    requires z == p;
    ensures result == result;
} by {
    step();
    fold(rec(z));
    unfold(rec(z));
}
