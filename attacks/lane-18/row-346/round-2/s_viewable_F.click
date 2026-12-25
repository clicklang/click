verifying "s_viewable_F.c";
import click::separation;
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns vec(n, d); owns *q;  } by { with (vec(n, d)) { have viewable(vec(n, d) * memory(*n)) and separate(vec(n, d), memory(*n)) by close(); } step_until(function.exit); close(); }