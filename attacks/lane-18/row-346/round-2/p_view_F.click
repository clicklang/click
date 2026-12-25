verifying "p_view_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { views vec(n, d); } by { with (vec(n, d)) { have separate(vec(n, d), memory(*n)) by close(); } step_until(function.exit); close(); }