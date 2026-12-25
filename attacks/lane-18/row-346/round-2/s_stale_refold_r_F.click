verifying "s_stale_refold_r_F.c";
import click::separation;
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns vec(n, d); owns *q; consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(memory(*q) * vec(n, d), memory(*slot)); } by { unfold(vec(n, d)); step(); fold(vec(n, d)); have separate(memory(*q) * vec(n, d), memory(*slot)) by close(); step_until(function.exit); close(); }