verifying "p_view_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { views vec(n, d); } by { with (vec(n, d)) {  } step_until(function.exit); close(); }