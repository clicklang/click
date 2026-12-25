verifying "g_req_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { owns *n;  ensures *n == old(*n); } by { step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); } by { with (vec(n, d)) { step(); } step_until(function.exit); close(); }