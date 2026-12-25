verifying "l_param2_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32 x, int32* d, int32* slot) { owns d[0..2]; requires slot == &d[1]; requires x == 1; } by { step(); step(); fold(vec(p, d)); have separate(vec(p, d), memory(*slot)) by close(); with (vec(p, d)) { step(); have *p == 2 by close(); }  unfold(vec(p, d)); step_until(function.exit); close(); }