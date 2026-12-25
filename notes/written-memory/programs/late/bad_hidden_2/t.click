verifying "t.c";
resource w(s: int32**) { owns *s; let v: int32* where s[0] == v; owns uninitialized(*v); }
resource gw(s: int32**, n: int32) { if n > 0 { owns w(s); } }
int32 g(int32** s, int32 n) { owns gw(s, n); ensures result == result; } by { if n > 0 { unfold(gw(s, n)); unfold(w(s)); step_until(function.exit); fold(w(s)); fold(gw(s, n)); close(); } else { step_until(function.exit); close(); } }
