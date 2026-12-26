verifying "n4.c";
resource peek(p: int32*) { views *p; fact *p == 1; }
int32 f(int32* s, int32* q) { views peek(s); ensures result == 1; } by { step(); with (peek(s)) { observe(peek(s)); step(); } step_until(function.exit); close(); }
