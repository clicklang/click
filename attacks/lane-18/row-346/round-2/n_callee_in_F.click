verifying "n_callee_in_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void g(int32* n) { owns *n; ensures *n == 2; } by { step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot));  } by { with (vec(n, d)) { step(); have separate(vec(n, d), memory(*slot)) by close(); } step_until(function.exit); close(); }