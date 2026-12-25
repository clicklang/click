verifying "u_inside_ctns_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); requires *n == 2; requires contains(vec(n, d), memory(d[1..2])); produces d[1..2]; } by { with(vec(n, d)) { step(); have contains(vec(n, d), memory(d[1..2])) by close(); } step_until(function.exit); close(); }