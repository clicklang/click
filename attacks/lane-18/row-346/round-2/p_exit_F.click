verifying "p_exit_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); ensures separate(vec(n, d), memory(*n)); } by { with (vec(n, d)) { step_until(function.exit); } close(); }