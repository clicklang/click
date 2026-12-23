verifying "k5.c";
resource h(n: uint64*, w: uint64) { owns n[0..1]; let cell: int32* where w == address(cell) + n[0]; }
void init(uint64* n, int32* q, uint64 w) { requires w == address(q) + 8u64; consumes n[0..1]; produces h(n, w); } by { step(); fold(h(n, w)); step_until(function.exit); close(); }
int32 f(uint64* n, int32* q, uint64 w) { requires w == address(q); consumes h(n, w); produces n[0..1]; ensures result == 5; } by { unfold(h(n, w)); step_until(function.exit); close(); }
int32 run() { ensures result == 5; }
