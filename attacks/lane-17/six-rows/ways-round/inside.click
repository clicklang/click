verifying "inside.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); requires n[0] == 1; requires slot == &d[1]; consumes d[1..2]; requires separate(vec(n, d), memory(*slot)); ensures 0 == 0; } by { with (vec(n, d)) { step(); have separate(vec(n, d), memory(*slot)) by { close(); } } step_until(function.exit); close(); }
