verifying "n_nest_innerclaim_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource outer(n: int32*, d: int32*) { owns vec(n, d); }
void f(int32* n, int32* d, int32* slot) { owns outer(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1];  } by { with (outer(n, d)) { have separate(vec(n, d), memory(*slot)) by close(); with (vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); } step_until(function.exit); close(); }