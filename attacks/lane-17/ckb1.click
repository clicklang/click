import click::separation;
verifying "ckb1.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
predicate apart(n: int32*, d: int32*, slot: int32*) { separate(vec(n, d), memory(*slot)) }
int32 f(int32* n, int32* d, int32* slot) {
    owns *n; owns d[0..2];
    requires *n == 1;
    requires apart(n, d, slot);
    ensures apart(n, d, slot);
} by {
    step();
    step();
    close();
}
