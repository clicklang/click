verifying "w_call_F.c";
resource h(n: uint64*, w: uint64) { owns n[0..2]; let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell); }
void set(uint64* n, int32* q) { owns n[0..2]; ensures n[0] == 8; ensures n[1] == address(q); } by { step_until(function.exit); close(); }
int32 g(uint64* n, uint64 w, int32* q) { consumes h(n, w); requires w == address(q) + 8u64; produces n[0..2]; ensures result == 5; } by { step(); step(); with (h(n, w)) { step(); } with (h(n, w)) { step(set); } unfold(h(n, w)); step(); have a == b by close(); step_until(function.exit); close(); }