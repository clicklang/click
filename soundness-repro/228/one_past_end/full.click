resource h(w: uint64, p: int32*) {
    let c: int32* where w == address(c) and c == p;
    owns c[0..1];
}
verifying "full.c";
int32 own(int32* y, uint64 w) {
    requires w == address(y);
    consumes y[0..1];
    produces h(w, y);
} by { fold(h(w, y)); step_until(function.exit); close(); }
int32 two(int32* x, int32* y, uint64 w) {
    requires w == address(x + 1);
    consumes h(w, y);
    produces y[0..1];
    ensures x + 1 == y;
} by { unfold(h(w, y)); step_until(function.exit); close(); }
int32 run() { ensures result == 5; }
