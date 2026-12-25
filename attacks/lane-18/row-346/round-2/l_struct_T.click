verifying "l_struct_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* d, int32* slot) { owns d[0..2]; requires slot == &d[1]; } by { step(); step(); fold(vec(&x.len, d)); have separate(vec(&x.len, d), memory(*slot)) by close(); with (vec(&x.len, d)) { step(); }  unfold(vec(&x.len, d)); step_until(function.exit); close(); }