resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 { if occ[k] == 0 { owns data[k..k + 1]; } }
}
verifying "t.c";
void clear(int32* occ) { owns occ[0..1]; ensures occ[0] == 0; }
void f(int32* data, int32* occ) {
    owns cells(data, occ);
    requires occ[0] == 1;
} by {
    unfold(cells(data, occ));
    step();
    unfold(cells(data, occ)[0]);
    step_until(function.exit);
    have occ[0] == 0;
    fold(cells(data, occ)[0]);
    fold(cells(data, occ));
    close();
}
int32 g(int32* data, int32* occ) {
    owns cells(data, occ);
    owns data[0..1];
    requires occ[0] == 1;
    ensures result == 1;
}
