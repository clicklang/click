verifying "t.c";
resource ac(data: int32*, occ: int32*, cap: int32) { owns occ[0..cap]; forall (k: int32) where 0 <= k and k < cap { if occ[k] == 0 { owns uninitialized(data[k..k + 1]); } } }
int32 h(int32* p) { views *p; ensures result == old(*p); }
int32 g(int32* d, int32* o, int32 c, int32 i) { owns ac(d, o, c); requires 0 <= i; requires i < c; ensures result == result; } by { unfold(ac(d, o, c)); if o[i] != 0 { step_until(function.exit); fold(ac(d, o, c)); close(); } else { unfold(ac(d, o, c)[i]); step_until(function.exit); fold(ac(d, o, c)[i]); fold(ac(d, o, c)); close(); } }
