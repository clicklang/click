verifying "iwrapsu_unf_T.c";
resource part(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field o: int32; owns part(n, d); }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); } by { unfold(v); with(part(n, d)) { step(); } fold(v);  step_until(function.exit); close(); }