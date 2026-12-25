verifying "i_inside_ctns_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); requires *n == 2; requires contains(v, memory(d[1..2])); produces d[1..2]; } by { with(v) { step(); have contains(v, memory(d[1..2])) by close(); } step_until(function.exit); close(); }