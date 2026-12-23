import click::separation;
verifying "chi2.c";
resource cells(d: int32*, k: int32) { owns d[0..k]; }
resource vec(n: int32*, d: int32*) { owns n[3]; owns cells(d, n[3]); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires n[3] == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    unfold(vec(n, d));
    unfold(cells(d, 1));
    step();
    fold(cells(d, 2));
    fold(vec(n, d));
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
