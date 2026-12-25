verifying "branch_join_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32* r, int32 c) { owns v: vec(n, d); owns *r; consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); }
by { branch ensuring { } { true => { unfold(v); step(); fold(v); } false => { step(); } } have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }