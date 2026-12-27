import click::separation;
verifying "both_open.c";
resource cell(x: int32*) { owns *x; }
extern void sc(int32* x, int32* y) { requires separate(cell(x), memory(*y)); ensures 0 == 0; }
void f(int32* p, int32* q) { owns cell(p); owns cell(q); ensures 0 == 0; } by { with (cell(q)) { with (cell(p)) { step(); } } step_until(function.exit); close(); }
