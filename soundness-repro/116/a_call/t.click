resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 { if occ[k] == 0 { owns data[k..k + 1]; } }
}
verifying "t.c";
void set7(int32* d) { owns d[0..1]; ensures d[0] == 7; }
void clear() { owns G[0..1]; ensures G[0] == 0; }
void f(int32* data, int32* occ) {
    requires occ == &G[0];
    consumes cells(data, occ);
    requires occ[0] == 1;
} by {
    unfold(cells(data, occ)); have occ[0] == 1 by { close(); }
    step(); unfold(cells(data, occ)[0]); step_until(function.exit); close();
}
int32 g(int32* data) {
    consumes cells(data, &G[0]); owns data[0..1]; requires G[0] == 1;
    ensures result == 1;
} by { step(); step(); step_until(function.exit); close(); }
