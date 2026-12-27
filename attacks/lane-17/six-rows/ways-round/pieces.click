verifying "pieces.c";
resource each(p: int32*) { forall (k: int32) where 0 <= k and k < 2 { owns p[k..k + 1]; } fact *p == 1; }
int32 rd(int32* p) { views *p; ensures result == *p; }
int32 f(int32* s) { owns each(s); ensures result == 1; } by { step(); with (each(s)) { observe(each(s)); step(); observe(each(s)); step(); } step_until(function.exit); close(); }
