verifying "p_alias_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); requires slot == n; } by { with (vec(n, d)) { have separate(vec(slot, d), memory(*n)) by close(); } step_until(function.exit); close(); }