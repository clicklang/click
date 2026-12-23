verifying "two.c";
resource h(n: uint64*, w: uint64) { owns n[0..2]; let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell); }
resource can(q: int32*, w: uint64) { fact w == address(q) + 8u64; }
void set(uint64* n, uint64 w, int32* q) { consumes n[0..2]; requires w == address(q) + 8u64; produces h(n, w); }
by { step(); step(); fold(h(n, w)); step_until(function.exit); close(); }
void start(uint64* n, uint64 w, int32* p) { consumes n[0..2]; requires w == address(p); produces h(n, w); }
by { step(); step(); fold(h(n, w)); step_until(function.exit); close(); }
int32 g(uint64* n, uint64 w, int32* q) { consumes h(n, w); consumes can(q, w); produces n[0..2]; ensures result == 5; }
by { step(); step(); unfold(h(n, w)); step(); unfold(can(q, w)); step(set); unfold(h(n, w)); step(); have a == b by { close(); } step_until(function.exit); close(); }
int32 run() { ensures result == 5; }
by { step(); step(); step(); step(); step(); step(); step(); step(); step(); step(start); fold(can(x, address(x + 2))); step(g); step(); step(); close(); }
