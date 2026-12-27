verifying "w.c";
resource R(p: int32*) { forall (k: int32) where 0 <= k and k < 2 { owns p[k..k + 1]; } fact *p == 1; }
int32 rd(int32* p) { views *p; ensures result == *p; }
void set(int32* p) { owns *p; ensures *p == 2; }
int32 f(int32* s) { owns R(s); ensures result == 2; } by { step(); with (R(s)) { step(); step();  step(); step(); step(); } step_until(function.exit); close(); }
