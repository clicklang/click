import click::separation;
verifying "both_open.c";
resource cell(x: int32*) { owns *x; }
extern void sc(int32* x, int32* y) { requires separate(cell(x), memory(*y)); ensures 0 == 0; }
void f(int32* p, int32* q) { owns cell(p); owns cell(q); ensures 0 == 0; } by { with (cell(p)) { have separate(cell(p), cell(q)) by { close(); } with (cell(q)) { step(); } } step_until(function.exit); close(); }
