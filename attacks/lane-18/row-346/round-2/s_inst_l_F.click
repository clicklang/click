verifying "s_inst_l_F.c";
import click::separation;
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns v: vec(n, d); owns *q; consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v * memory(*q), memory(*slot)); } by { with (v) { step(); } have separate(v * memory(*q), memory(*slot)) by close(); step_until(function.exit); close(); }