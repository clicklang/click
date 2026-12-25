verifying "p_elem_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); requires *n == 1; } by { with (vec(n, d)) { have separate(vec(n, d), memory(d[0..1])) by close(); } step_until(function.exit); close(); }