import click::separation;
verifying "bva7.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { owns vec(n, d); requires *n == 2; produces d[1..2]; ensures *n == 1; } by { unfold(vec(n, d)); step_until(function.exit); fold(vec(n, d)); close(); }
int32 f(int32* n, int32* d) { owns *n; owns d[0..4]; ensures result == 0; } by { step(); step(); fold(vec(n, d)); unfold(vec(n, d)); fold(vec(n, d)); step(); have contains(vec(n, d), memory(d[0..2])) by { close(); } unfold(vec(n, d)); step_until(function.exit); close(); }
