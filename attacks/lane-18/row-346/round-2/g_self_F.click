verifying "g_self_F.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void g(int32* n) { owns *n; ensures *n == old(*n); } by { step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); } by { with (vec(n, d)) { step(); have separate(vec(n, d), memory(*n)) by close(); } step_until(function.exit); close(); }