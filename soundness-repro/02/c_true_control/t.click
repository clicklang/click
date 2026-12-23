resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if occ[k] == 0 { owns data[k..k + 1]; }
    }
}
verifying "t.c";
void f(int32* data, int32* occ) {
    owns occ[0..4]; consumes data[0..4];
    requires occ[0] == 0;
    requires forall (k: int32) { 0 <= k and k < 4 implies occ[k] == 0 };
} by {
    step(); step();
    fold(cells(data, occ)[..]);
    unfold(cells(data, occ)[0]);
    step_until(function.exit);
    close();
}
