verifying "t.c";
resource w(s: int32**, n: int32) { if n > 0 { owns *s; owns uninitialized(s[0][0..1]); } }
int32 h(int32* p) { views *p; ensures result == old(*p); }
int32 g(int32** s, int32 n) { owns w(s, n); ensures result == result; } by { if n > 0 { unfold(w(s, n)); step_until(function.exit); fold(w(s, n)); close(); } else { step_until(function.exit); close(); } }
