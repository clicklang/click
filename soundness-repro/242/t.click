resource cells(d: int64*, occ: int32*, n: int32) {
    owns occ[0..n];
    forall (k: int32) where 0 <= k and k < n { if occ[k] == 0 { owns d[k..k + 1]; } }
}
verifying "t.c";
int32 g(int64* d, int32 n) { owns d[0..n]; ensures result == 1; }
int32 f(int64* d, int32* occ, int32 n) {
    consumes cells(d, occ, n);
    requires 0 < n;
    requires forall (k: int32) { 0 <= k and k < n implies occ[k] == 0 };
    ensures result == 1;
} by {
    unfold(cells(d, occ, n));
    unfold(cells(d, occ, n)[..]);
    step(); step(); close();
}
