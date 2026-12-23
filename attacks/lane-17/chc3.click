import click::separation;
verifying "chb1.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    unfold(vec(n, d));
    step();
    fold(vec(n, d));
    have separate(at(statement(0).entry, vec(n, d)), memory(*slot)) by close();
    step();
    close();
}
