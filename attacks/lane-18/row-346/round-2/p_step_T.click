verifying "p_step_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); requires *n == 1; } by { with (vec(n, d)) { step();  } step_until(function.exit); close(); }