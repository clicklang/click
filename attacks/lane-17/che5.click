import click::separation;
verifying "che5.c";
resource cells(occ: int32*, d: int32*) { owns occ[0..2]; forall (k: int32) where 0 <= k and k < 2 { if occ[k] == 0 { owns d[k..k + 1]; } } }
int32 f(int32* occ, int32* d, int32* slot) {
    owns cells(occ, d);
    consumes d[1..2];
    requires occ[1] == 1;
    requires separate(cells(occ, d), memory(*slot));
    ensures separate(cells(occ, d), memory(*slot));
} by {
    unfold(cells(occ, d));
    step();
    fold(cells(occ, d)[1]);
    fold(cells(occ, d));
    have separate(cells(occ, d), memory(*slot)) by close();
    step();
    close();
}
