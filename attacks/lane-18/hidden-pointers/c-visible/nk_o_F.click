verifying "nk_o_F.c";
resource h(n: uint64*, w: uint64) { owns n[0..2]; let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell); }
resource outer(n: uint64*, w: uint64) { owns h(n, w); }
int32 g(uint64* n, uint64 w, int32* q) { consumes outer(n, w); owns *q; requires w == address(q) + 8u64; produces n[0..2]; ensures result == 5; } by { step(); step(); with (outer(n, w)) { with (h(n, w)) { step(); } } step(); with (outer(n, w)) { with (h(n, w)) { step(); } } unfold(outer(n, w)); unfold(h(n, w)); have a == b by close(); step_until(function.exit); close(); }