import click::separation;
verifying "cda1.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { owns vec(n, d); requires *n == 2; produces d[1..2]; ensures *n == 1; } by { unfold(vec(n, d)); step_until(function.exit); fold(vec(n, d)); close(); }
int32 f(int32* n, int32* d) { owns *n; owns d[0..4]; ensures result == 7; } by { step(); step(); fold(vec(n, d)); step(); have separate(at(statement(2).entry, vec(n, d)), memory(d[1..2])) by { close(); } unfold(vec(n, d)); step_until(function.exit); close();  }
