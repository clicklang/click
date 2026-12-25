verifying "s_ctns_l_F.c";
import click::separation;
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns vec(n, d); owns *q; produces d[1..2]; requires *n == 2; requires contains(vec(n, d) * memory(*q), memory(d[1..2])); } by { with (vec(n, d)) { step(); } have contains(vec(n, d) * memory(*q), memory(d[1..2])) by close(); step_until(function.exit); close(); }