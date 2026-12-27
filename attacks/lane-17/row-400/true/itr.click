verifying "itr.c";
resource itr(p: int32*) { forall (k: int32) where 0 <= k and k < 2 { owns p[k..k + 1]; } fact *p == 1; }
int32 rd(int32* p) { views *p; ensures result == *p; }
int32 f(int32* s) { owns itr(s); ensures result == 1; } by { step(); with (itr(s)) { observe(itr(s)); step(); observe(itr(s)); step(); } step_until(function.exit); close(); }
