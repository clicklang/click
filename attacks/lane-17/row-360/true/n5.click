verifying "n5.c";
resource inner(p: int32*) { owns *p; fact *p == 1; }
resource outer(p: int32*, q: int32*) { owns inner(p); owns *q; }
int32 f(int32* s, int32* q) { owns outer(s, q); ensures result == 1; } by { step(); with (outer(s, q)) { with (inner(s)) { observe(inner(s)); step(); } } step_until(function.exit); close(); }
