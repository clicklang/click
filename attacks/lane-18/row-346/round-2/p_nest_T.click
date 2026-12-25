verifying "p_nest_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource outer(n: int32*, d: int32*) { owns vec(n, d); }
void f(int32* n, int32* d, int32* slot) { owns outer(n, d); } by { with (outer(n, d)) { with (vec(n, d)) {  } } step_until(function.exit); close(); }