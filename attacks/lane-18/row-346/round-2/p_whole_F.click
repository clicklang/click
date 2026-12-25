verifying "p_whole_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); } by { with (vec(n, d)) { have separate(memory(d[0..*n]), vec(n, d)) by close(); } step_until(function.exit); close(); }