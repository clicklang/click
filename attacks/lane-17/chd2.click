import click::separation;
verifying "chd2.c";
resource two(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { owns two(n, d); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    unfold(vec(n, d));
    unfold(two(n, d));
    step();
    fold(two(n, d));
    fold(vec(n, d));
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
