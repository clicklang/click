verifying "before_in_write_T.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) { owns vec(n, d); owns *q;  } by { have separate(vec(n, d), memory(*q)) by close(); with (vec(n, d)) { step(); have separate(vec(n, d), memory(*q)) by close(); } step_until(function.exit); close(); }