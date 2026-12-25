verifying "l_ptrless_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* d, int32* slot) { owns d[0..2]; requires slot == &d[1]; } by { step(); step(); fold(vec(&x, d)); have separate(vec(&x, d), memory(*slot)) by close(); with (vec(&x, d)) { step(); }  unfold(vec(&x, d)); step_until(function.exit); close(); }