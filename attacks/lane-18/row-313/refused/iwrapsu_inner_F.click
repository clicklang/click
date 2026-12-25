verifying "iwrapsu_inner_F.c";
resource part(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field o: int32; owns part(n, d); }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; } by { with(v) { have separate(part(n, d), memory(*slot)) by close(); with(part(n, d)) { step(); } have separate(part(n, d), memory(*slot)) by close(); } step_until(function.exit); close(); }