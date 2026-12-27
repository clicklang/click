verifying "pieces.c";
resource r(p: int32*) { owns p[0..2]; fact *p == 1; }
resource part(p: int32*) { owns p[0..1]; }
void hide(int32* p) { consumes p[0..1]; produces part(p); } by { fold(part(p)); step_until(function.exit); close(); }
void back(int32* p) { consumes part(p); produces p[0..1]; ensures p[0] == 2; } by { unfold(part(p)); step(); step_until(function.exit); close(); }
int32 f(int32* s) { owns r(s);  ensures result == 1; } by { with (r(s)) { step(); step(); observe(r(s)); step(); step(); step(); step(); } step_until(function.exit); close(); }
