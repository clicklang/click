verifying "a_rev_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* m, int32* d, int32* slot) { owns vec(m, d); requires m == n; consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(vec(m, d), memory(*slot)); } by { with (vec(m, d)) { step(); have *n == 2 by close(); have *m == 2 by close(); }  step_until(function.exit); close(); }