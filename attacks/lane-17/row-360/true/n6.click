verifying "n6.c";
resource inner(p: int32*) { owns *p; fact *p == 1; }
resource outer(p: int32*, q: int32*) { owns inner(p); owns *q; fact *q == 2; }
int32 f(int32* s, int32* q) { owns outer(s, q); ensures result == 1; ensures *q == 2; } by { step(); with (outer(s, q)) { with (inner(s)) { step(); observe(outer(s, q)); } } step_until(function.exit); close(); }
