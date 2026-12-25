verifying "in_other_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns vec(n, d); owns *q; owns vec(slot, slot + 1); } by { with (vec(n, d)) { have separate(vec(n, d), vec(slot, slot + 1)) by close(); } step_until(function.exit); close(); }